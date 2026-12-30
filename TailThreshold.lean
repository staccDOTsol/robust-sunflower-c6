import HalvingTail

/-!
Turn a rational error tolerance into an exact integer round count.
The only logarithm here is Lean core's floor log₂ on natural numbers.
-/
set_option autoImplicit false

namespace RobustSunflowerC6.Tail

open Adaptive

/-- floor((m/q) log₂(u/v)), for u ≥ v > 0, q > 0. -/
def rounds (m q u v : Nat) : Nat := (u ^ m / v ^ m).log2 / q

/-- Both sides of the floor, proved without any real arithmetic. -/
theorem rounds_spec {m q u v : Nat} (hq : 0 < q) (hv : 0 < v) (hvu : v ≤ u) :
    let t := rounds m q u v
    (2^t)^q * v^m ≤ u^m ∧ u^m < (2^(t+1))^q * v^m := by
  let w := u ^ m / v ^ m
  have hden : 0 < v ^ m := Nat.pow_pos hv
  have hw : 1 ≤ w := (Nat.le_div_iff_mul_le hden).mpr (by
    rw [Nat.one_mul]
    exact Nat.pow_le_pow_left hvu _)
  dsimp only [rounds]
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.le_div_iff_mul_le hden,
    ← Nat.div_lt_iff_lt_mul hden]
  refine ⟨(Nat.le_log2 (Nat.ne_of_gt hw)).mp (Nat.div_mul_le_self _ _), ?_⟩
  apply (Nat.log2_lt (Nat.ne_of_gt hw)).mp
  exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)

/-- A single cutoff test covers the entire unbounded range u/v ≥ K.
The factor 50 is twice 25 to absorb the possible lost round. -/
theorem rounds_sufficient {q e K u v : Nat} (hq : 0 < q) (hv : 0 < v)
    (hvu : v ≤ u) (hK : K * v ≤ u) (hc : 50^q ≤ 9^q * K^e) :
    25 * u < 9 * 2 ^ rounds (q+e) q u v * v := by
  let t := rounds (q+e) q u v
  have hup : u^(q+e) < (2^(t+1))^q * v^(q+e) :=
    (rounds_spec (m := q+e) hq hv hvu).2
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt hq)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := v^e)
  calc
    (2 * (25 * u))^q * v^e = 50^q * u^q * v^e := by
      rw [← Nat.mul_assoc, Nat.mul_pow]
    _ ≤ 9^q * K^e * u^q * v^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = 9^q * (u^q * (K*v)^e) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 9^q * (u^q * u^e) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _))
    _ = 9^q * u^(q+e) := by rw [Nat.pow_add]
    _ < 9^q * ((2^(t+1))^q * v^(q+e)) :=
      Nat.mul_lt_mul_of_pos_left hup (Nat.pow_pos (by decide))
    _ = (2 * (9 * 2^t * v))^q * v^e := by
      rw [Nat.pow_add v, Nat.pow_succ 2, Nat.mul_pow 2, Nat.mul_pow (9 * 2^t),
        Nat.mul_pow 9, Nat.mul_pow (2^t)]
      ac_rfl

variable {σ : Type} {D a b : Nat}

/-- Strict failure bound for ε = a/b. At price L = 24/5 per round the
coefficient of log₂(k/ε) is (24/5)·(q+e)/q. -/
theorem tail_threshold (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
    {q e K : Nat} (hq : 0 < q) (hK : K * a ≤ p.level x * b)
    (hc : 50^q ≤ 9^q * K^e) :
    let t := rounds (q+e) q (p.level x * b) a
    b * (D ^ t - wins p t x) < a * D ^ t := by
  let t := rounds (q+e) q (p.level x * b) a
  have hle : a ≤ p.level x * b :=
    Nat.le_trans (Nat.le_of_lt hab) (Nat.le_mul_of_pos_left _ hk)
  have hs := rounds_sufficient hq ha hle hK hc
  apply Nat.lt_of_mul_lt_mul_left (a := 9 * 2^t)
  calc
    9 * 2^t * (b * (D^t - wins p t x)) =
        b * (9 * 2^t * (D^t - wins p t x)) := Nat.mul_left_comm _ _ _
    _ ≤ b * (25 * p.level x * D^t) := Nat.mul_le_mul_left _ (adaptive_tail hd p t x hk)
    _ = 25 * (p.level x * b) * D^t := by ac_rfl
    _ < 9 * 2^t * a * D^t := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos hd)
    _ = 9 * 2^t * (a * D^t) := Nat.mul_assoc _ _ _

/-- For k/ε ≥ 2^27 the adaptive tail needs coefficient 131/25 = 5.24.
Here (24/5)·(131/120) = 131/25. -/
theorem tail_524 (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
    (hK : 2^27 * a ≤ p.level x * b) :
    let t := rounds 131 120 (p.level x * b) a
    b * (D ^ t - wins p t x) < a * D ^ t :=
  tail_threshold hd p x hk ha hab (q := 120) (e := 11) (by decide) hK (by decide)

/-- At the original coefficient 6, k/ε ≥ 953 already suffices. -/
theorem tail_six (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
    (hK : 953 * a ≤ p.level x * b) :
    let t := rounds 5 4 (p.level x * b) a
    b * (D ^ t - wins p t x) < a * D ^ t :=
  tail_threshold hd p x hk ha hab (q := 4) (e := 1) (by decide) hK (by decide)

/-- An explicit family of coefficients tending to 24/5. For any positive
integer q, at k/ε ≥ 6^q use (24/5)·(1+1/q) and the exact floor schedule. -/
theorem tail_variable (hd : 0 < D) (p : Process σ D D (rates D)) (x : σ)
    (hk : 1 ≤ p.level x) (ha : 0 < a) (hab : a < b)
    {q : Nat} (hq : 0 < q) (hK : 6^q * a ≤ p.level x * b) :
    let t := rounds (q+1) q (p.level x * b) a
    b * (D ^ t - wins p t x) < a * D ^ t := by
  apply tail_threshold hd p x hk ha hab hq hK
  rw [Nat.pow_one, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

end RobustSunflowerC6.Tail
