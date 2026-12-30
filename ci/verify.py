"""Run from the checkout root with python3 -I -B ci/verify.py."""
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PIN = "leanprover/lean4:v4.37.1"
COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
MANIFEST = Path("SHA256SUMS.txt")
CONTRACT = Path("ci/contract.json")
WORKFLOW = ".github/workflows/lean-and-companion-ci.yml"
CERT = "cert_robust_sf_c6.json"
GENERATOR = "certify_robust_sf_c6.py"
TESTS = "test_certify_robust_sf_c6.py"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LEAN = ["lean", "-j8", "-DautoImplicit=false", "-DwarningAsError=true"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    result = {}
    for name, value in pairs:
        require(name not in result, f"duplicate key {name}")
        result[name] = value
    return result


def run(cmd, cwd, env, *, source=None):
    proc = subprocess.run(cmd, input=source, cwd=cwd, env=env, capture_output=True,
                          stdin=subprocess.DEVNULL if source is None else None, timeout=1200)
    if proc.returncode or proc.stderr:
        raise SystemExit(f"{cmd} exited {proc.returncode}\n"
                         + (proc.stdout + proc.stderr)[-4000:].decode("utf-8", errors="replace"))
    return proc.stdout


# Read the module's own declarations, including generated proofs and private
# constants. Import Lean only here, never into the proof being compiled.
PROBE = r"""import Lean
import MODULE
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  let mut rows : Array Json := #[]
  for name in env.header.moduleData[idx.toNat]!.constNames do
    let info ← getConstInfo name
    if info.isUnsafe then throwError "unsafe declaration {name}"
    let theoremFlag ← match info with
      | .axiomInfo _ => throwError "custom axiom {name}"
      | .thmInfo _ => pure true
      | _ => pure false
    let deps ← collectAxioms name
    rows := rows.push (toJson (name.toString, theoremFlag, deps.map fun a => a.toString))
  IO.println (Json.arr rows).compress
"""


def compile_module(path, build, env):
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*\.lean", path), f"bad module path {path}")
    module = Path(path).stem
    dest = build / path
    shutil.copyfile(path, dest)
    output = run([*LEAN, "-t0", "-o", module + ".olean", path], build, env)
    require(not output, f"{path} unexpected output {output[:500]!r}")
    rows = run([*LEAN, "--stdin"], build, env, source=PROBE.replace("MODULE", module).encode())
    proofs, other = {}, {}
    for name, (is_theorem, deps) in unique(json.loads(rows)).items():
        require(set(deps) <= ALLOWED and len(deps) == len(set(deps)),
                f"{path} {name} disallowed dependencies {deps}")
        (proofs if is_theorem else other)[name] = sorted(deps)
    require(proofs, f"empty theorem inventory for {path}")
    return proofs, other


def checkout_files(directory=Path(".")):
    for path in directory.iterdir():
        require(not path.is_symlink(), f"unexpected symlink {path}")
        if path == Path(".git"):
            continue
        if path.is_dir():
            yield from checkout_files(path)
        else:
            require(path.is_file(), f"not a regular file: {path}")
            yield path.as_posix()


def integrity(original):
    files = set(checkout_files()) - {MANIFEST.name}
    require({WORKFLOW, str(CONTRACT), "ci/verify.py", "lean-toolchain", "P0_FIX_RESULT.md",
             CERT, GENERATOR, TESTS} <= files, "required gate files missing")
    # Require exact canonical bytes, including LF, two spaces, and sorted paths.
    # --strict alone accepts a valid manifest that omits files.
    raw = MANIFEST.read_bytes()
    require(raw == original, "manifest changed during the run")
    lines = raw.decode("utf-8").splitlines(keepends=True)
    listed = []
    for line in lines:
        match = re.fullmatch(r"[0-9a-f]{64}  ([A-Za-z0-9_./-]+)\n", line)
        require(match, f"malformed checksum line {line!r}")
        listed.append(match[1])
    require(listed == sorted(files),
            f"noncanonical, duplicate or mismatched manifest entries: {sorted(set(listed) ^ files)}")
    run(["sha256sum", "--strict", "--check", MANIFEST.name], ROOT, os.environ)
    print(f"Strict SHA-256 verified for all {len(files)} files", flush=True)
    return files


def check_source(path, proofs, counts):
    # This source-level check only classifies the hand-written subset. The
    # authoritative, exhaustive name and dependency check uses the compiler.
    code = re.sub(r"/-.*?-/|--[^\n]*", "", Path(path).read_text(encoding="utf-8"), flags=re.S)
    banned = re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|opaque|"
                       r"ofReduceBool|ofReduceNat|run_cmd|implemented_by|extern)\b", code)
    require(not banned, f"{path}: excluded Lean token {banned}")
    options = re.findall(r"\bset_option\s+([^\n]+)", code)
    for opt in options:
        require(re.fullmatch(r"autoImplicit false|(?:maxRecDepth|maxHeartbeats|"
                             r"exponentiation\.threshold) [0-9]+ in", opt), f"{path}: option {opt}")
    if path.startswith("RobustSunflower"):
        require(not re.search(r"\bimport\b", code), f"{path} must be standalone")
    namespace = None
    seen = set()
    named = {"public": 0, "private": 0}
    for line in code.splitlines():
        if line.startswith("namespace "):
            require(not namespace, f"{path}: unexpected nested namespace")
            namespace = line.split()[1]
        elif line.startswith("end "):
            require(namespace == line.split()[1], f"{path}: mismatched namespace")
            namespace = None
        m = re.match(r"^(private )?theorem (\S+)", line)
        if m:
            prefix = f"_private.{Path(path).stem}.0." if m[1] else ""
            name = prefix + str(namespace) + "." + m[2]
            require(name in proofs and name not in seen, f"{path}: missing or duplicate {name}")
            seen.add(name)
            named["private" if m[1] else "public"] += 1
    require(not namespace and len(seen) == len(re.findall(r"\btheorem\b", code))
            and named == counts, f"{path}: unexpected theorem syntax or counts {named}")
    return len(seen)


def check_proofs(contract, temp, env):
    proofs = contract["proofs"]
    # Only the original modules import one another. The four standalone
    # versions repeat namespaces and must each have a clean environment.
    standalone = [f"RobustSunflowerV{i}.lean" for i in range(2, 6)]
    groups = [[p for p in proofs if p not in standalone]] + [[p] for p in standalone]
    named_total = compiled_total = largest = 0
    for group in groups:
        with tempfile.TemporaryDirectory(dir=temp) as directory:
            build = Path(directory)
            for path in group:
                named = check_source(path, proofs[path], contract["named_theorems"][path])
                actual, other = compile_module(path, build, dict(env, LEAN_PATH=directory))
                for section, results in (("proofs", actual), ("other_declarations", other)):
                    expected = contract[section][path]
                    for name in sorted(results.keys() | expected.keys()):
                        require(name in results and name in expected and results[name] == expected[name],
                                f"{path} {name}: expected {expected.get(name)}, got {results.get(name)}")
                size = sum(p.stat().st_size for p in build.iterdir())
                largest = max(largest, size)
                require(size < 30_000_000, f"build too large: {size} bytes")
                named_total += named
                compiled_total += len(actual)
                print(f"{path}: {named} named, {len(actual)} compiled theorems, "
                      f"{len(other)} other declarations, exact axioms matched", flush=True)
    print(f"{named_total} named / {compiled_total} compiled theorems including generated proofs. "
          f"Largest build {largest} bytes", flush=True)


def check_certificate(stdout, fresh, expected):
    require(fresh.is_file() and not fresh.is_symlink(), "missing fresh certificate")
    raw = fresh.read_bytes()
    require(raw == Path(CERT).read_bytes(), "regenerated certificate differs from committed bytes")
    report, sep, summary = stdout.partition(b"\nCERTIFIED HALVING BOUNDS c=6: ")
    require(sep and summary == raw, "printed certificate differs from fresh JSON")
    data = json.loads(raw, object_pairs_hook=unique)
    require(data["ok"] is True and data["float_free"] is True and data["c"] == 6
            and data["scope"] == "numerical_halving_bounds" and data["precision_digits"] == 60
            and data["J0"] == 28 and data["exact_k_range"] == [2, 69]
            and data["dyadic_J_range"] == [7, 27], "unexpected C6 scope or status")
    # Reconcile the complete, contiguous finite partition with the saved maximum.
    rows = report.decode("utf-8").splitlines()[1:]
    blocks = [("7a", 70, 127), ("7b", 128, 128), ("8a", 129, 255), ("8b", 256, 256)]
    blocks += [(str(j), 2**(j - 1) + 1, 2**j) for j in range(9, data["J0"])]
    exact = [f"k={k}" for k in range(2, 70)]
    labels = exact + [f"J={j} k={lo}..{hi}" for j, lo, hi in blocks]
    require(len(rows) == len(labels), "missing or extra C6 cases")
    counts, ratios = [], {}
    for row, label in zip(rows, labels):
        match = re.fullmatch(r"  (.+) \(([1-9][0-9]*) boxes, max_rat=(\S+)\)", row)
        require(match and match[1] == label, f"expected {label}, got {row}")
        counts.append(int(match[2]))
        ratio = Decimal(match[3])
        require(ratio.is_finite() and 0 < ratio < 1, f"uncertified case {label}")
        ratios[label.split()[0]] = ratio
    worst = max(ratios, key=ratios.get)
    coverage = {"exact_cases": len(exact), "dyadic_cases": len(blocks),
                "exact_boxes": sum(counts[:len(exact)]), "dyadic_boxes": sum(counts[len(exact):]),
                "total_boxes": sum(counts)}
    require(coverage == expected and sum(counts) == data["total_boxes"]
            and worst == data["worst_box"][0] == "J=7a"
            and ratios[worst] == Decimal(data["max_pr_over_eps"]) < Decimal("0.998401"),
            f"C6 coverage or maximum mismatch: {coverage}, {worst}")
    print(f"C6: {len(rows)} cases, {sum(counts)} boxes, J0={data['J0']}, "
          f"maximum {ratios[worst]} at {worst}", flush=True)


def companions(contract, temp, env):
    programs = contract["companions"]
    audits = ["verify_next_step.py"] + [f"verify_next_step_v{i}.py" for i in range(2, 6)]
    require(set(programs) == {GENERATOR, TESTS, *audits}, "unexpected companion inventory")
    work = temp / "replay"
    work.mkdir()
    for path in [*programs, *contract["proofs"]]:
        shutil.copyfile(path, work / path)
    # No saved JSON in the workspace. Tests consume only the freshly replayed file.
    for script in [GENERATOR, TESTS, *audits]:
        print(f"Running {script}", flush=True)
        command = [sys.executable, "-I", "-B", script]
        for invalid in (command + ["--unexpected"], [sys.executable, "-O", *command[1:]]):
            rejected = subprocess.run(invalid, cwd=work, env=env, capture_output=True,
                                      stdin=subprocess.DEVNULL, timeout=15)
            require(rejected.returncode > 0 and rejected.stderr and not rejected.stdout,
                    f"{script}: invalid invocation did not fail cleanly")
        if script == GENERATOR:
            require(not (work / CERT).exists(), "unexpected pre-existing certificate")
        output = run(command, work, env)
        spec = programs[script]
        require(output and sha256(output).hexdigest() == spec["stdout_sha256"]
                and len(output) == spec["stdout_bytes"], f"{script}: stdout differs from contract")
        if script == GENERATOR:
            check_certificate(output, work / CERT, spec["coverage"])
        elif script == TESTS:
            result = json.loads(output, object_pairs_hook=unique)
            require(result == spec["result"] and result["skipped"] == 0
                    and result["tests_run"] == len(set(result["tests"])) > 0, "incomplete tests")
            print(f"{result['tests_run']} tests, {result['skipped']} skipped", flush=True)
        else:
            summary = [s for s in output.decode("utf-8").splitlines()
                       if s.endswith("private theorems") or s.endswith(" declarations")
                       or s.endswith("literal statement comparisons")]
            require(summary and summary == spec["counts"], f"{script}: counts differ")
            print(" | ".join(summary), flush=True)
    require((work / CERT).read_bytes() == Path(CERT).read_bytes(), "certificate changed after tests")


def main():
    require(__debug__ and sys.flags.isolated and sys.dont_write_bytecode and len(sys.argv) == 1
            and Path.cwd() == ROOT, "run python3 -I -B ci/verify.py at the checkout root")
    manifest = MANIFEST.read_bytes()
    files = integrity(manifest)
    require(Path("lean-toolchain").read_bytes() == (PIN + "\n").encode(), "wrong Lean pin")
    contract = json.loads(CONTRACT.read_bytes(), object_pairs_hook=unique)
    require(set(contract) == {"proofs", "other_declarations", "named_theorems",
                              "companions", "reviewed_sha256"}, "bad contract schema")
    modules = {f for f in files if f.endswith(".lean")}
    scripts = {f for f in files if f.endswith((".py", ".cpp"))} - {"ci/verify.py"}
    for key in ("proofs", "other_declarations", "named_theorems"):
        require(set(contract[key]) == modules, f"incomplete {key} inventory")
    require(set(contract["companions"]) == scripts, "untested or missing companions")
    reviewed = contract["reviewed_sha256"]
    require(set(reviewed) == modules | scripts | {CERT, WORKFLOW}, "incomplete reviewed digests")
    for path, digest in reviewed.items():
        require(sha256(Path(path).read_bytes()).hexdigest() == digest,
                f"{path} differs from reviewed revision")
    with tempfile.TemporaryDirectory(prefix="robust-sunflower-") as scratch:
        env = dict(os.environ, ELAN_TOOLCHAIN=PIN, TMPDIR=scratch, LEAN_PATH=scratch)
        version = run(["lean", "--version"], ROOT, env).decode().strip()
        require(version.startswith("Lean (version 4.37.1,") and f"commit {COMMIT}," in version,
                f"unexpected Lean: {version}")
        print(version, flush=True)
        # The independent CLI replays use a separate source copy. At most
        # one standalone .olean and the small original dependency tree overlap.
        with ThreadPoolExecutor(max_workers=1) as pool:
            replay = pool.submit(companions, contract, Path(scratch), env)
            check_proofs(contract, Path(scratch), env)
            replay.result()
    require(integrity(manifest) == files, "checkout changed")


if __name__ == "__main__":
    main()
