"""Check the complete standalone V5 source and audit named declarations in memory."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ["lean"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENTRY = {"scaledProduct", "scaled_bound", "powers_le", "tilt_of", "tilt_ratio", "log_le",
         "coefficient_lt_v4", "contraction_lt_v4", "singleton_base", "twice_fail", "half_base",
         "round_price_390", "early_rounds", "real_threshold_390", "spread_390", "sunflower_390",
         "tilted_mass", "tilted_term", "shifted_loss", "contract_base", "coefficient_lt_four",
         "geometric_margin", "round_price", "low_entries", "high_gap",
         "spread_3995484453094503844481789", "sunflower_3995484453094503844481789",
         "Price", "RealPrice", "RealPrice390", "charge_step",
         "contract_step", "high_loss", "low_step", "legacy_tail", "legacy_524", "family_tail",
         "spread_threshold", "spread_threshold_390", "real_threshold",
         "robust_sunflower", "robust_nonempty", "success_iff", "wins_coupled"}


# Check the external statements against literals, independently of local notation.
# Only the 39/10 statements have a ninth-boundary hypothesis.
STATEMENTS = """
namespace RobustSunflowerC6.Bridge
open Sampling
variable {α : Type} [DecidableEq α] {X : List α} {H : List (List α)}

example {k a b P Q e f : Nat}
    (hx : X.Nodup) (hH : Bounded X H k) (hF : 0 < H.length)
    (hs : QSpread a b H) (hk : 1 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < Q) (hp : P ≤ Q)
    (he : 0 < e) (hef : e < f)
    (h : P = Q ∨ (k*f)^(3995484453094503844481789*Q*a) ≤ 2^(1000000000000000000000000*P*b)*e^(3995484453094503844481789*Q*a)) :
    f * avg P Q X (fail H) < e * Q^X.length :=
  spread_threshold hx hH hF hs hk ha hb hq hp he hef h

example {k a b P Q e f : Nat}
    (hx : X.Nodup) (hH : Bounded X H k) (hF : 0 < H.length)
    (hs : QSpread a b H) (hk : 1 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < Q) (hp : P ≤ Q)
    (he : 0 < e) (hef : e < f)
    (h9 : k*479959897538^9*f < 2*1000000000000^9*e)
    (h : P = Q ∨ (k*f)^(39*Q*a) ≤ 2^(10*P*b)*e^(39*Q*a)) :
    f * avg P Q X (fail H) < e * Q^X.length :=
  spread_threshold_390 hx hH hF hs hk ha hb hq hp he hef h9 h

example {k : Nat} {q p ε : UnitCut}
    (hx : X.Nodup) (hH : Bounded X H k) (hF : 0 < H.length)
    (hs : ∀ a b, 0 < a → a < b → q.upper a b → QSpread a b H)
    (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
    (ht : ∀ P Q, P < Q → p.upper P Q →
      ∃ a b e f, 0 < a ∧ a < b ∧ q.upper a b ∧ 0 < e ∧ ε.lower e f ∧
        (k*f)^(3995484453094503844481789*Q*a) ≤ 2^(1000000000000000000000000*P*b)*e^(3995484453094503844481789*Q*a)) :
    (failureCut p X H).Less ε :=
  spread_3995484453094503844481789 hx hH hF hs hk he he' ht

example {k : Nat} {γ ε : UnitCut}
    (hx : X.Nodup) (hH : Bounded X H k) (hf : Simple H)
    (hF : 1 < H.length) (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
    (ht : ∀ P Q, P < Q → γ.upper P Q →
      ∃ a b e f, 0 < a ∧ a < b ∧ (rootCut H.length k).upper a b ∧ 0 < e ∧ ε.lower e f ∧
        (k*f)^(3995484453094503844481789*Q*a) ≤ 2^(1000000000000000000000000*P*b)*e^(3995484453094503844481789*Q*a)) :
    ∃ c, c.Nodup ∧ c.length ≤ k ∧
      (∀ x : α, x ∈ c ↔ ∀ s ∈ H, c ⊆ s → x ∈ s) ∧
      (∃ S ∈ H, ∃ T ∈ H, c ⊆ S ∧ c ⊆ T ∧ ¬(S ⊆ T ∧ T ⊆ S)) ∧
      (failureCut γ X (link H c)).Less ε :=
  sunflower_3995484453094503844481789 hx hH hf hF hk he he' ht

example {k : Nat} {q p ε : UnitCut}
    (hx : X.Nodup) (hH : Bounded X H k) (hF : 0 < H.length)
    (hs : ∀ a b, 0 < a → a < b → q.upper a b → QSpread a b H)
    (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
    (h9 : ε.lower (k*479959897538^9) (2*1000000000000^9))
    (ht : ∀ P Q, P < Q → p.upper P Q →
      ∃ a b e f, 0 < a ∧ a < b ∧ q.upper a b ∧ 0 < e ∧ ε.lower e f ∧
        (k*f)^(39*Q*a) ≤ 2^(10*P*b)*e^(39*Q*a)) :
    (failureCut p X H).Less ε :=
  spread_390 hx hH hF hs hk he he' h9 ht

example {k : Nat} {γ ε : UnitCut}
    (hx : X.Nodup) (hH : Bounded X H k) (hf : Simple H)
    (hF : 1 < H.length) (hk : 1 ≤ k) (he : ε.lower 0 1) (he' : ε.upper 1 1)
    (h9 : ε.lower (k*479959897538^9) (2*1000000000000^9))
    (ht : ∀ P Q, P < Q → γ.upper P Q →
      ∃ a b e f, 0 < a ∧ a < b ∧ (rootCut H.length k).upper a b ∧ 0 < e ∧ ε.lower e f ∧
        (k*f)^(39*Q*a) ≤ 2^(10*P*b)*e^(39*Q*a)) :
    ∃ c, c.Nodup ∧ c.length ≤ k ∧
      (∀ x : α, x ∈ c ↔ ∀ s ∈ H, c ⊆ s → x ∈ s) ∧
      (∃ S ∈ H, ∃ T ∈ H, c ⊆ S ∧ c ⊆ T ∧ ¬(S ⊆ T ∧ T ⊆ S)) ∧
      (failureCut γ X (link H c)).Less ε :=
  sunflower_390 hx hH hf hF hk he he' h9 ht

example {n a b u v z t : Nat}
    (hx : X.Nodup) (hH : Bounded X H n)
    (hF : 0 < H.length) (hs : QSpread a b H) (hn : 1 ≤ n)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hz : 0 < z)
    (hp : 423127487813376909700454779*a*v ≤ 100000000000000000000000000*b*u)
    (hpz : 309*a*v ≤ 100*b*z) (ht : z+t*u ≤ v) :
    2 * 1000000000000^(t+1) * avg (z+t*u) v X (fail H) ≤
      n * (479959897538^(t+1) * v^X.length) :=
  family_tail hx hH hF hs hn ha hb hu hz hp hpz ht

example : 479959897538 * 25 < 12 * 1000000000000 := contraction_lt_v4
example : 3995484453094503844481789 * 1000000000 <
    3995484529 * 1000000000000000000000000 := coefficient_lt_v4
example : 3995484453094503844481789 < 4 * 1000000000000000000000000 := coefficient_lt_four

end RobustSunflowerC6.Bridge
"""


def declarations(source):
    # This file uses one named namespace per section, without nesting.
    ns = None
    code = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    if re.search(r"\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|import|opaque)\b", code):
        raise SystemExit("Excluded keyword in Lean source")
    if len(re.findall(r"\btheorem\b", code)) != len(re.findall(
            r"^(?:private )?theorem ", code, flags=re.M)):
        raise SystemExit("Unexpected theorem syntax")
    for line in code.splitlines():
        if line.startswith("namespace "):
            if ns:
                raise SystemExit("Unexpected nesting")
            ns = line.split()[1]
        if line.startswith("end "):
            if ns != line.split()[1]:
                raise SystemExit("Mismatched namespace")
            ns = None
        m = re.match(r"^(private )?(theorem|def|abbrev|structure) (\S+)", line)
        if m:
            if not ns:
                raise SystemExit("Unscoped declaration")
            yield ns + "." + m[3], m[2], bool(m[1])


def main():
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit(f"usage: python3 -I -B {Path(__file__).name}")
    version = subprocess.check_output(LEAN + ["--short-version"], cwd=ROOT, text=True).strip()
    commit = subprocess.check_output(LEAN + ["--githash"], cwd=ROOT, text=True).strip()
    if version != "4.37.1" or commit != "6be762c4573d467cf3159beda61a8e74cc269a36":
        raise SystemExit("Expected Lean 4.37.1")
    print(f"Lean {version} ({commit})", flush=True)
    path = ROOT / "RobustSunflowerV5.lean"
    data = path.read_bytes()
    source = data.decode("utf-8")
    items = list(declarations(source))
    if len(items) != 348 or sum(kind == "theorem" for _, kind, _ in items) != 255:
        raise SystemExit("Expected 348 declarations including 255 theorems")
    names = {name for name, _, _ in items}
    if len(items) != len(names) or not all("RobustSunflowerC6.Bridge." + n in names for n in ENTRY):
        raise SystemExit("Missing entry point or duplicate name")
    counts = Counter()
    proofs = Counter()
    checks = "".join(f"#print axioms {name}\n" for name, _, _ in items)
    print(f"SHA-256 {sha256(data).hexdigest()}  {path.name}", flush=True)
    proc = subprocess.run(LEAN + ["-DautoImplicit=false", "-DwarningAsError=true",
                                 "-j8", "-t0", "--stdin"], cwd=ROOT,
                          input=source + STATEMENTS + checks, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    # Lean can wrap comma-separated axiom lists after long private names.
    # Join continuation lines only, then check the entire list for every name.
    lines = re.sub(r",\n +", ", ", proc.stdout).splitlines()
    if proc.returncode or len(lines) != len(items):
        print(proc.stdout, end="")
        raise SystemExit("Build or declaration count failed")
    for (name, kind, local), line in zip(items, lines):
        printed, sep, result = line.partition("' ")
        if not sep or printed.removeprefix("'_private._stdin.0.").removeprefix("'") != name:
            raise SystemExit(f"Expected {name}, got {line}")
        if result == "does not depend on any axioms":
            deps = set()
        else:
            m = re.fullmatch(r"depends on axioms: \[(.+)\]", result)
            if not m or not (deps := set(m[1].split(", "))) <= ALLOWED:
                raise SystemExit(f"Unexpected dependency in {line}")
        if name.rsplit(".", 1)[-1] in {
                "spread_390", "sunflower_390", "family_tail", "spread_threshold", "spread_threshold_390",
                "spread_3995484453094503844481789", "sunflower_3995484453094503844481789"}:
            print(line)
        if kind == "theorem":
            counts[local] += 1
            proofs[", ".join(sorted(deps)) or "none"] += 1
    if path.read_bytes() != data:
        raise SystemExit("Source changed during verification")
    print(f"PASS {sum(counts.values())} theorems ({counts[False]} public + "
          f"{counts[True]} private), {len(items)} declarations")
    print(f"Checked {STATEMENTS.count('example ')} literal statement comparisons")
    for name, n in sorted(proofs.items()):
        print(f"{n} theorems using {name}")


if __name__ == "__main__":
    main()
