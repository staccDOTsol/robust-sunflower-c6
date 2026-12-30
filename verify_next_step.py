"""Build the local Lean proof from source and audit every named theorem."""

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ["lean"]
MODULES = [
    "RobustSunflowerC6", "SpreadCover", "AdaptiveCDF", "BinomialTail",
    "TerminalHit", "HalvingTail", "PathBudget", "RoundBounds", "TailThreshold",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(build, *args, source=None):
    cmd = LEAN + ["-DautoImplicit=false", "-DwarningAsError=true", *args]
    proc = subprocess.run(cmd, cwd=ROOT, env=dict(os.environ, LEAN_PATH=build),
                          input=source, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if proc.returncode:
        raise SystemExit(proc.stdout or f"Lean exited with status {proc.returncode}")
    return proc.stdout


def audit(build, names, source):
    checks = "".join(f"#print axioms {name}\n" for name in names)
    output = run(build, "-t0", "--stdin", source=source + "\n" + checks)
    lines = output.splitlines()
    if len(lines) != len(names):
        raise SystemExit(f"Unexpected audit output\n{output}")
    for name, line in zip(names, lines):
        printed, sep, result = line.partition("' ")
        if not sep or printed.removeprefix("'_private._stdin.0.").removeprefix("'") != name:
            raise SystemExit(f"Expected {name}, got {line}")
        if result == "does not depend on any axioms":
            continue
        match = re.fullmatch(r"depends on axioms: \[(.+)\]", result)
        if not match or not set(match[1].split(", ")) <= ALLOWED:
            raise SystemExit(f"Axiom audit failed for {line}")
    print(output, end="")


def main():
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit(f"usage: python3 -I -B {Path(__file__).name}")
    version = subprocess.check_output(LEAN + ["--short-version"], cwd=ROOT, text=True).strip()
    commit = subprocess.check_output(LEAN + ["--githash"], cwd=ROOT, text=True).strip()
    if version != "4.37.1" or commit != "6be762c4573d467cf3159beda61a8e74cc269a36":
        raise SystemExit("Expected Lean 4.37.1")
    print(f"Lean {version} ({commit})", flush=True)
    public = []
    private_count = 0
    with tempfile.TemporaryDirectory(prefix="sunflower-lean-") as build:
        for module in MODULES:
            path = ROOT / (module + ".lean")
            source = path.read_text(encoding="utf-8")
            # The original release mentions excluded tactics in its opening comment.
            code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
            if re.search(r"\b(sorry|admit|native_decide|sorryAx|unsafe|axiom)\b", code):
                raise SystemExit(f"Excluded declaration or tactic in {path.name}")
            output = run(build, "-o", str(Path(build) / (module + ".olean")), path.name)
            if output:
                raise SystemExit(output)
            print(f"PASS {path.name}", flush=True)
            # Each source file has one namespace. Private names must be
            # queried within their defining source, before the module closes.
            [ns] = re.findall(r"^namespace (\S+)", code, re.M)
            private = []
            for local, name in re.findall(r"^(private )?theorem (\S+)", code, re.M):
                (private if local else public).append(ns + "." + name)
            if private:
                audit(build, private, source)
                private_count += len(private)
        imports = "".join(f"import {module}\n" for module in MODULES)
        audit(build, public, imports)
    if (len(public), private_count) != (70, 26):
        raise SystemExit("Unexpected public/private theorem counts")
    print(f"PASS {len(public)} public + {private_count} private theorems")


if __name__ == "__main__":
    main()
