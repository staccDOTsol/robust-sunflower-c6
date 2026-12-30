/-
Exact bound for missing m independent singletons with inclusion rate a/d.
The integer polynomial argument uses no real exponentials or rounding.
-/
set_option autoImplicit false

namespace RobustSunflowerC6.Tail

/-- Homogeneous degree-four polynomial for 24 d^4 times the first five
    terms of the exponential series at y/d. -/
def P4 (y d : Nat) : Nat :=
  24 * d ^ 4 + 24 * y * d ^ 3 + 12 * y ^ 2 * d ^ 2 + 4 * y ^ 3 * d + y ^ 4

/-- One more independent miss is enough to pay for increasing y by a.
    After moving the subtraction, the polynomial difference has
    nonnegative coefficients in a, d and y. -/
theorem P4_step (d y a : Nat) : (d - a) * P4 (y + a) d ≤ d * P4 y d := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  unfold P4
  grind only

/-- On m trials with a hit outcomes and b miss outcomes out of d,
    the b^m all-miss strings obey this exact weighted count. -/
theorem miss_mul_P4 {d a b : Nat} (hab : a + b = d) (m : Nat) :
    b ^ m * P4 (m * a) d ≤ d ^ m * P4 0 d := by
  have hb : d - a = b := Nat.sub_eq_of_eq_add' hab.symm
  rw [← hb]
  induction m with
  | zero =>
    rw [Nat.zero_mul, Nat.pow_zero, Nat.pow_zero]
    exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.pow_succ (d - a), Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (P4_step d (n * a) a))
    rw [Nat.mul_left_comm, Nat.pow_succ', Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ih

/-- At y/d ≥ 87/125 the gain is strictly greater than two.
    Clear denominators by homogeneity before testing the endpoint. -/
theorem P4_double {d y : Nat} (hd : 0 < d) (hy : 87 * d ≤ 125 * y) :
    2 * P4 0 d < P4 y d := by
  have scale (u v k : Nat) : P4 (u * k) (v * k) = P4 u v * k ^ 4 := by
    unfold P4
    grind only
  have mono (u v k : Nat) (h : u ≤ v) : P4 u k ≤ P4 v k := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    unfold P4
    grind only
  have endpoint : 2 * P4 0 125 < P4 87 125 := by decide
  apply Nat.lt_of_mul_lt_mul_right (a := 125 ^ 4)
  calc
    2 * P4 0 d * 125 ^ 4 = 2 * P4 0 125 * d ^ 4 := by unfold P4; grind only
    _ < P4 87 125 * d ^ 4 := Nat.mul_lt_mul_of_pos_right endpoint (Nat.pow_pos hd)
    _ = P4 (87 * d) (125 * d) := (scale _ _ _).symm
    _ ≤ P4 (125 * y) (125 * d) := mono _ _ _ hy
    _ = P4 y d * 125 ^ 4 := by rw [Nat.mul_comm 125 y, Nat.mul_comm 125 d, scale]

/-- If m·(a/d) ≥ 87/125 then the independent all-miss probability is
    strictly below 1/2. This includes the endpoint a = d. -/
theorem terminal_hit {d a m : Nat} (hd : 0 < d) (ha : a ≤ d)
    (h : 87 * d ≤ 125 * m * a) : 2 * (d - a) ^ m < d ^ m := by
  rw [Nat.mul_assoc] at h
  have gain := P4_double hd h
  apply Nat.lt_of_mul_lt_mul_right (a := P4 (m * a) d)
  calc
    2 * (d - a) ^ m * P4 (m * a) d
        = 2 * ((d - a) ^ m * P4 (m * a) d) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (d ^ m * P4 0 d) := Nat.mul_le_mul_left 2 (miss_mul_P4 (Nat.add_sub_of_le ha) m)
    _ = d ^ m * (2 * P4 0 d) := Nat.mul_left_comm _ _ _
    _ < d ^ m * P4 (m * a) d := Nat.mul_lt_mul_of_pos_left gain (Nat.pow_pos hd)

end RobustSunflowerC6.Tail
