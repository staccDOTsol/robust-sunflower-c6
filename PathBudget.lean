import RobustSunflowerC6
import HalvingTail

/-!
Budget for every halving path, using the reserves of the adaptive certificate.
A pair (a,d) represents a/d. Denominators are multiplied without rounding.
-/

set_option autoImplicit false

namespace RobustSunflowerC6.Tail

/-- Prepend the nonterminal charge of rank n to a tail of cost a/d.
For ranks 0 and 1 the reserve difference is zero. -/
def charge (n : Nat) (cost : Nat × Nat) : Nat × Nat :=
  (spendDen n * cost.1 + spendNum n * cost.2, spendDen n * cost.2)

/-- Include the final reserve exactly once, even for a path ending 1 → 0
or one that stops before reaching the final phase. -/
def pathCost (cur : Nat) (rest : List Nat) : Nat × Nat :=
  (cur :: rest).foldr charge (145000, 1000000)

/-- The available budget is reserve(n)/10^6 below 128 and 1 - 1/(4n) above. -/
def Fits (n : Nat) (cost : Nat × Nat) : Prop :=
  0 < cost.2 ∧
    if n < 128 then 1000000 * cost.1 ≤ reserve n * cost.2
    else 4 * n * cost.1 + cost.2 ≤ 4 * n * cost.2

private theorem gap_mono {a d u v : Nat} (hp : 0 < u) (h : u * a + d + d ≤ u * d) (huv : u ≤ v) :
    v * a + d + d ≤ v * d := by
  have had : a ≤ d :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (by omega) h) hp
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le huv
  rw [Nat.add_mul, Nat.add_mul]
  have hw := Nat.mul_le_mul_left w had
  omega

private theorem high_child {n m a d : Nat} (hn : 128 ≤ n) (hm : m ≤ n / 2)
    (h : Fits m (a, d)) : 4 * n * a + d + d ≤ 4 * n * d := by
  obtain ⟨_, hc⟩ := h
  by_cases hl : m < 128
  · rw [ite_eq_left hl] at hc
    have hb : 1000000 * a ≤ 996000 * d :=
      Nat.le_trans hc (Nat.mul_le_mul_right _ (reserve_bounds m hl).2)
    exact gap_mono (u := 512) (by decide) (by omega) (by omega)
  · rw [ite_eq_right hl] at hc
    change 4 * m * a + d ≤ 4 * m * d at hc
    apply gap_mono (u := 2 * (4 * m)) (by omega) _ (by omega)
    rw [Nat.mul_assoc, Nat.mul_assoc 2 (4 * m)]
    omega

private theorem charge_fits {n m : Nat} {cost : Nat × Nat} (hm : m ≤ n / 2)
    (h : Fits m cost) : Fits n (charge n cost) := by
  rcases cost with ⟨a, d⟩
  have hd : 0 < d := h.1
  by_cases hl : n < 128
  · have hml : m < 128 := by omega
    have hu := h.2
    rw [ite_eq_left hml] at hu
    have ha : 1000000 * a ≤ reserve (n / 2) * d :=
      Nat.le_trans hu (Nat.mul_le_mul_right _ (reserve_mono hm (by omega)))
    have hres := reserve_mono (show n / 2 ≤ n by omega) hl
    rw [charge, spendDen, spendNum, ite_eq_left hl, ite_eq_left hl, Fits, ite_eq_left hl]
    refine ⟨Nat.mul_pos (by decide) hd, ?_⟩
    change 1000000 * (1000000 * a + (reserve n - reserve (n / 2)) * d)
      ≤ reserve n * (1000000 * d)
    rw [Nat.mul_left_comm (reserve n)]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans (Nat.add_le_add_right ha _)
    rw [← Nat.add_mul, Nat.add_sub_of_le hres]
    exact Nat.le_refl _
  · have hn : 128 ≤ n := by omega
    have hb := high_child hn hm h
    rw [charge, spendDen, spendNum, ite_eq_right hl, ite_eq_right hl, Nat.one_mul, Fits, ite_eq_right hl]
    refine ⟨Nat.mul_pos (by omega) hd, ?_⟩
    change 4 * n * (4 * n * a + d) + 4 * n * d ≤ 4 * n * (4 * n * d)
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hb

theorem path_fits (cur : Nat) (rest : List Nat) (h : isLegalPath cur rest) :
    Fits cur (pathCost cur rest) := by
  induction rest generalizing cur with
  | nil =>
    apply charge_fits (m := 0) (Nat.zero_le _)
    unfold Fits
    decide
  | cons nxt rest ih =>
    obtain ⟨_, hn, hrest⟩ := h
    exact charge_fits hn (ih nxt hrest)

theorem path_budget_lt_one (cur : Nat) (rest : List Nat) (h : isLegalPath cur rest) :
    (pathCost cur rest).1 < (pathCost cur rest).2 := by
  obtain ⟨hd, hc⟩ := path_fits cur rest h
  by_cases hl : cur < 128
  · rw [ite_eq_left hl] at hc
    have hu := Nat.le_trans hc (Nat.mul_le_mul_right _ (reserve_bounds cur hl).2)
    omega
  · rw [ite_eq_right hl] at hc
    apply Nat.lt_of_not_ge
    intro hge
    have := Nat.mul_le_mul_left (4 * cur) hge
    omega

end RobustSunflowerC6.Tail
