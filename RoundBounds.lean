import PathBudget
import SpreadCover
import TerminalHit

/-!
From a one-round first moment to the retry cap, and from a cheap partial
cover to a large supply of distinct singleton targets for the last round.
-/
set_option autoImplicit false

namespace RobustSunflowerC6.Tail

open Adaptive

/-- Outcomes whose realized cost (in units 1/S) meets or exceeds the spend. -/
def expensive (n S : Nat) (values : List Nat) : List Nat :=
  values.filter fun z => decide (spendNum n * S ≤ spendDen n * z)

private theorem markov_count (n S : Nat) (values : List Nat) :
    (expensive n S values).length * (spendNum n * S) ≤ spendDen n * values.sum := by
  induction values with
  | nil => simp [expensive]
  | cons x xs ih =>
    unfold expensive at *
    rw [List.filter_cons, List.sum_cons, Nat.mul_add]
    split
    · rename_i hx
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (of_decide_eq_true hx) ih
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- One entry per equiprobable outcome. If mean cost is at most loss(n)/24^n,
the number of expensive outcomes obeys the actual Process.mass field. -/
theorem markov_mass {n S : Nat} (hn : 2 ≤ n) (hS : 0 < S) (values : List Nat)
    (hd : 0 < values.length)
    (he : 24^n * values.sum ≤ values.length * loss n * S) :
    values.length * (expensive n S values).length ≤
      values.length * retry (rates values.length) n := by
  have hlen : (expensive n S values).length ≤ values.length := List.filter_sublist.length_le
  apply (mass_iff hd hlen).mpr
  rw [ite_eq_right (show ¬n ≤ 1 by omega), capDen, capNum]
  apply Nat.le_of_mul_le_mul_right _ hS
  calc
    _ = 24^n * ((expensive n S values).length * (spendNum n * S)) := by ac_rfl
    _ ≤ 24^n * (spendDen n * values.sum) := Nat.mul_le_mul_left _ (markov_count n S values)
    _ = spendDen n * (24^n * values.sum) := Nat.mul_left_comm _ _ _
    _ ≤ spendDen n * (values.length * loss n * S) := Nat.mul_le_mul_left _ he
    _ = _ := by ac_rfl

variable {α : Type}

/-- Cost numerator with denominator b^(d+1), for sets of size at most d+1. -/
def coverSum (a b d : Nat) (U : List (List α)) : Nat :=
  (U.map fun u => a ^ u.length * b ^ (d + 1 - u.length)).sum

private theorem singleton_sum (a b d : Nat) (U : List (List α)) (T : List α) :
    coverSum a b d (U ++ T.map (fun x => [x])) =
      coverSum a b d U + T.length * (a * b^d) := by
  unfold coverSum
  rw [List.map_append, List.sum_append]
  apply congrArg (Nat.add _)
  induction T with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_singleton,
      Nat.pow_one, Nat.add_sub_cancel, List.length_cons, Nat.succ_mul, Nat.add_comm]

variable [DecidableEq α]

/-- If U together with singleton targets T covers F, and U has been paid
from the path's nonterminal charges, the distinct targets have q-mass
strictly greater than the terminal reserve 145000/1000000. -/
theorem singleton_supply {a b d cur : Nat} {rest : List Nat}
    {F U : List (List α)} {T : List α} (hb : 0 < b) (hF : 0 < F.length) (hs : QSpread a b F)
    (hu : ∀ u ∈ U, u.Nodup ∧ u.length ≤ d+1)
    (hc : Covers (U ++ T.map (fun x => [x])) F)
    (hl : isLegalPath cur rest)
    (hpay : (1000000 * coverSum a b d U + 145000 * b^(d+1)) * (pathCost cur rest).2 ≤
      1000000 * b^(d+1) * (pathCost cur rest).1) :
    145 * b < 1000 * T.eraseDups.length * a := by
  have hc' : Covers (U ++ T.eraseDups.map (fun x => [x])) F := by
    intro s h
    obtain ⟨u, hm, hsub⟩ := hc s h
    refine ⟨u, ?_, hsub⟩
    simpa only [List.mem_append, List.mem_map, List.mem_eraseDups] using hm
  have hu' : ∀ u ∈ U ++ T.eraseDups.map (fun x => [x]), u.Nodup ∧ u.length ≤ d+1 := by
    intro u h
    rcases List.mem_append.mp h with h | h
    · exact hu _ h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      simp
  have hcov : b^(d+1) ≤ coverSum a b d (U ++ T.eraseDups.map (fun x => [x])) :=
    q_spread_cover_cost_ge_one a b (d+1) F _ hF hs hc' hu'
  rw [singleton_sum] at hcov
  have strict := Nat.lt_of_le_of_lt hpay (Nat.mul_lt_mul_of_pos_left
    (path_budget_lt_one cur rest hl) (Nat.mul_pos (by decide) (Nat.pow_pos hb)))
  have hcheap := Nat.lt_of_mul_lt_mul_right strict
  have h := Nat.lt_of_lt_of_le hcheap (Nat.mul_le_mul_left 1000000 hcov)
  rw [Nat.mul_add, Nat.pow_succ' (m := b)] at h
  have h' := Nat.lt_of_add_lt_add_left h
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 1000000, ← Nat.mul_assoc] at h'
  have h'' := Nat.lt_of_mul_lt_mul_right h'
  rw [Nat.mul_assoc 1000000] at h''
  rw [Nat.mul_assoc 1000]
  omega

private theorem terminal_scale {a b m u v : Nat} (hm : 145 * b < 1000 * m * a)
    (hv : 0 < v) (hp : 24 * a * v ≤ 5 * b * u) :
    87 * v ≤ 125 * m * u := by
  have h1 := Nat.mul_lt_mul_of_pos_right hm hv
  have h2 := Nat.mul_le_mul_left m hp
  rw [Nat.mul_assoc 145, Nat.mul_assoc 1000, Nat.mul_assoc 1000, Nat.mul_assoc m] at h1
  rw [Nat.mul_assoc 24, Nat.mul_assoc 5, Nat.mul_left_comm m 24,
    Nat.mul_left_comm m 5, Nat.mul_left_comm m b] at h2
  apply Nat.le_of_lt
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  rw [Nat.mul_left_comm b 87, Nat.mul_assoc 125, Nat.mul_left_comm b 125]
  omega

/-- Each distinct remaining singleton is sampled independently at u/v ≥
(24/5)·(a/b). Fewer than half the outcome strings miss all targets. -/
theorem terminal_miss {a b d cur u v : Nat} {rest : List Nat}
    {F U : List (List α)} {T : List α}
    (hb : 0 < b) (hF : 0 < F.length) (hs : QSpread a b F)
    (hu : ∀ z ∈ U, z.Nodup ∧ z.length ≤ d+1)
    (hc : Covers (U ++ T.map (fun x => [x])) F)
    (hl : isLegalPath cur rest)
    (hpay : (1000000 * coverSum a b d U + 145000 * b^(d+1)) * (pathCost cur rest).2 ≤
      1000000 * b^(d+1) * (pathCost cur rest).1)
    (hv : 0 < v) (huv : u ≤ v) (hp : 24 * a * v ≤ 5 * b * u) :
    2 * (v - u) ^ T.eraseDups.length < v ^ T.eraseDups.length :=
  terminal_hit hv huv (terminal_scale (singleton_supply hb hF hs hu hc hl hpay) hv hp)

end RobustSunflowerC6.Tail
