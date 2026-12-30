import AdaptiveCDF
import BinomialTail

/-!
A rational tail certificate for the adaptive halving process at L = 24/5.
All ranks are covered. The low-rank witnesses are cumulative budgets in
millionths and potentials in units of 1/9000. Their construction is immaterial,
since the kernel checks the inequalities directly from the binomial sum.
-/
set_option autoImplicit false

namespace RobustSunflowerC6.Tail

open Adaptive

private def reserveTable : List Nat :=
  [145000, 145000, 341599, 560428, 560439, 695310, 729419, 819887,
   819887, 830608, 843929, 893802, 894215, 911041, 921083, 947217,
   947554, 948154, 948154, 956665, 956665, 963890, 966848, 975383,
   975631, 975631, 975631, 975631, 980131, 986724, 986759, 989598,
   989599, 990927, 991117, 991122, 991122, 991122, 991122, 992700,
   992700, 992700, 992700, 993172, 993172, 994108, 994126, 994798,
   994798, 994831, 995554, 995554, 995554, 995559, 995559, 995559,
   995559, 995559, 995559, 995559, 995559, 995717, 995721, 995822,
   995822, 995826, 995864, 995999, 995999, 995999, 995999, 996000,
   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000,
   996000, 996000, 996000, 996000, 996000, 996000, 996000, 996000]

private def potentialTable : List Nat :=
  [9000, 9000, 25116, 36306, 63624, 83088, 93325, 121996,
   141993, 173642, 195494, 232414, 232414, 243488, 283188, 334094,
   334094, 355144, 374241, 411582, 415816, 448333, 502719, 549605,
   549605, 549605, 549605, 555096, 595007, 625901, 710016, 761120,
   761120, 761120, 761120, 768661, 770317, 796976, 847600, 874706,
   874706, 874706, 917628, 941525, 1026360, 1048995, 1125647, 1154524,
   1154524, 1154524, 1154524, 1154524, 1154524, 1154524, 1154524, 1154524,
   1202526, 1216279, 1270837, 1292132, 1437737, 1456600, 1544747, 1568984,
   1568984, 1568984, 1568984, 1568984, 1568984, 1568984, 1568984, 1568984,
   1568984, 1568984, 1602947, 1612520, 1703061, 1711385, 1759308, 1769822,
   1769822, 1769822, 1769822, 1769822, 1841037, 1847100, 1888755, 1894731,
   2057843, 2063194, 2104453, 2111214, 2257064, 2263084, 2316673, 2324646,
   2324646, 2324646, 2324646, 2324646, 2324646, 2332835, 2332835, 2332835,
   2332835, 2332835, 2332835, 2332835, 2332835, 2332835, 2332835, 2332835,
   2408908, 2412892, 2435779, 2439103, 2544455, 2547320, 2586601, 2589006,
   2877623, 2879832, 2916007, 2918894, 3091990, 3094555, 3141257, 3144637]

def reserve (n : Nat) : Nat := reserveTable.getD n 0

def potential (n : Nat) : Nat :=
  if n < 128 then potentialTable.getD n 0 else 25000 * n - 6300

/-- At low ranks, spend (reserve n - reserve (n/2))/10^6.
At high ranks spend 1/(4n). -/
def spendNum (n : Nat) : Nat :=
  if n < 128 then reserve n - reserve (n / 2) else 1

def spendDen (n : Nat) : Nat := if n < 128 then 1000000 else 4 * n

/-- The retry cap is E(n) divided by the spend. -/
def capNum (n : Nat) : Nat := spendDen n * loss n

def capDen (n : Nat) : Nat := spendNum n * 24 ^ n

private abbrev Row (n : Nat) : Prop :=
  145000 ≤ reserve n ∧ reserve n ≤ 996000 ∧
  reserve (n - 1) ≤ reserve n ∧
  9000 ≤ potential n ∧ potential n ≤ 25000 * max 1 n ∧
  potential (n - 1) ≤ potential n ∧
  (64 ≤ n → potential n + 6300 ≤ 25000 * n) ∧
  (2 ≤ n →
    0 < capDen n ∧
    2 * potential (n / 2) ≤ potential n ∧
    2 * (potential n - potential (n / 2)) * capNum n ≤
      (potential n - 2 * potential (n / 2)) * capDen n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem rows : (List.range 128).all (fun n => decide (Row n)) = true := by
  decide +kernel

private theorem row {n : Nat} (h : n < 128) : Row n :=
  of_decide_eq_true (List.all_eq_true.mp rows n (List.mem_range.mpr h))

theorem reserve_bounds (n : Nat) (h : n < 128) :
    145000 ≤ reserve n ∧ reserve n ≤ 996000 :=
  ⟨(row h).1, (row h).2.1⟩

theorem reserve_mono {i j : Nat} (h : i ≤ j) (hj : j < 128) : reserve i ≤ reserve j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (ih (by omega)) (row hj).2.2.1

theorem potential_bounds (n : Nat) :
    9000 ≤ potential n ∧ potential n ≤ 25000 * max 1 n ∧
    (64 ≤ n → potential n + 6300 ≤ 25000 * n) := by
  by_cases h : n < 128
  · obtain ⟨_, _, _, a, b, _, c, _⟩ := row h
    exact ⟨a, b, c⟩
  · rw [potential, ite_eq_right h]
    omega

theorem potential_mono {i j : Nat} (h : i ≤ j) : potential i ≤ potential j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    by_cases h : j + 1 < 128
    · exact (row h).2.2.2.2.2.1
    · have hj := (potential_bounds j).2.1
      conv => rhs; rw [potential, ite_eq_right h]
      omega

private theorem high_gap {p q n : Nat} (hn : 128 ≤ n)
    (hp : p = 25000 * n - 6300) (hq : q + 6300 ≤ 25000 * (n/2)) :
    2 * q ≤ p ∧ 2 * (p - q) ≤ (p - 2 * q) * (4 * n) := by
  have h1 : 6300 ≤ p - 2 * q := by omega
  have h2 := Nat.mul_le_mul_right (4 * n - 1) h1
  rw [Nat.mul_sub (p - 2 * q), Nat.mul_one] at h2
  omega

/-- The same local inequality at every rank, using the infinite binomial
bound from 128 on. In particular the spend is strictly positive. -/
theorem certificate (n : Nat) (hn : 2 ≤ n) :
    0 < capDen n ∧
    2 * potential (n / 2) ≤ potential n ∧
    2 * (potential n - potential (n / 2)) * capNum n ≤
      (potential n - 2 * potential (n / 2)) * capDen n := by
  by_cases h : n < 128
  · exact (row h).2.2.2.2.2.2.2 hn
  have hi : 128 ≤ n := Nat.le_of_not_gt h
  have hcap : (4 * n) * capNum n ≤ capDen n := by
    rw [capNum, capDen, spendNum, spendDen, ite_eq_right h, ite_eq_right h, Nat.one_mul]
    calc
      4 * n * (4 * n * loss n) = 16 * n * n * loss n := by
        change _ = 4 * 4 * n * n * loss n
        ac_rfl
      _ ≤ 24 ^ n := loss_high n hi
  obtain ⟨h1,h2⟩ := high_gap hi (show potential n = _ by rw [potential, ite_eq_right h])
    ((potential_bounds (n/2)).2.2 (by omega))
  refine ⟨?_, h1, Nat.le_trans (Nat.mul_le_mul_right _ h2) ?_⟩
  · rw [capDen, spendNum, ite_eq_right h, Nat.one_mul]
    exact Nat.pow_pos (by decide)
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hcap

private theorem mix_step {p q a b r d : Nat} (hb : 0 < b) (hpq : 2*q ≤ p)
    (hc : 2 * (p - q) * a ≤ (p - 2 * q) * b)
    (hr : r ≤ d) (h : r * b ≤ d * a) :
    2 * (r * p + (d - r) * q) ≤ d * p := by
  have hmain : 2 * (p - q) * r ≤ (p - 2 * q) * d := by
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [Nat.mul_assoc, Nat.mul_right_comm _ d b]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [Nat.mul_comm d, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hc
  have hq := Nat.mul_le_mul_right q hr
  have hq' := Nat.mul_le_mul_left r (show q ≤ p by omega)
  have hp := Nat.mul_le_mul_left d hpq
  rw [Nat.mul_left_comm] at hp
  rw [Nat.mul_assoc, Nat.sub_mul, Nat.sub_mul, Nat.mul_assoc 2 q,
    Nat.mul_comm p r, Nat.mul_comm q r, Nat.mul_comm p d, Nat.mul_comm q d] at hmain
  rw [Nat.sub_mul]
  omega

theorem potential_step {d : Nat} {r : Nat → Nat} (hr : ∀ i, r i ≤ d)
    (hcap : ∀ n, 2 ≤ n → r n * capDen n ≤ d * capNum n) :
    ∀ n, 2 ≤ n → ∀ m, m ≤ n / 2 →
      2 * (r n * potential n + (d - r n) * potential m) ≤ d * potential n := by
  intro n hn m hm
  obtain ⟨hb, hpq, hc⟩ := certificate n hn
  exact Nat.le_trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (potential_mono hm)) _))
    (mix_step hb hpq hc (hr n) (hcap n hn))
/-- Largest admissible number of retries among D equiprobable outcomes. -/
def rates (D n : Nat) : Nat :=
  if n ≤ 1 then D / 2 else min D (D * capNum n / capDen n)

theorem rates_le (D n : Nat) : rates D n ≤ D := by
  unfold rates
  split
  · exact Nat.div_le_self _ _
  · exact Nat.min_le_left _ _

theorem rates_terminal (D : Nat) : 2 * rates D 0 ≤ D := by
  rw [rates, ite_eq_left (by decide), Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem rates_cap (D n : Nat) (hn : 2 ≤ n) :
    rates D n * capDen n ≤ D * capNum n := by
  rw [rates, ite_eq_right (by omega)]
  exact (Nat.le_div_iff_mul_le (certificate n hn).1).mp (Nat.min_le_right _ _)

/-- With d = D, the Process.mass field means exactly these local tests. -/
theorem mass_iff {D n a : Nat} (hd : 0 < D) (ha : a ≤ D) :
    D * a ≤ D * retry (rates D) n ↔
      if n ≤ 1 then 2 * a ≤ D else a * capDen n ≤ D * capNum n := by
  rw [show D * a ≤ D * retry (rates D) n ↔ a ≤ retry (rates D) n from
    ⟨fun h => Nat.le_of_mul_le_mul_left h hd, Nat.mul_le_mul_left D⟩]
  unfold retry
  split
  · rw [rates, ite_eq_left (by decide), Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
  · rename_i hn
    rw [rates, ite_eq_right hn]
    have hp := (certificate n (by omega)).1
    exact ⟨fun h => (Nat.le_div_iff_mul_le hp).mp (Nat.le_trans h (Nat.min_le_right _ _)),
      fun h => Nat.le_min_of_le_of_le ha ((Nat.le_div_iff_mul_le hp).mpr h)⟩

/-- Quantitative tail for all legal adaptive processes and all horizons.
For k ≥ 1 the fraction of losing strings is at most (25/9)·k·2^(-t). -/
theorem adaptive_tail {σ : Type} {D : Nat} (hd : 0 < D)
    (p : Process σ D D (rates D)) (t : Nat) (x : σ) (hk : 1 ≤ p.level x) :
    9 * 2 ^ t * (D ^ t - wins p t x) ≤ 25 * p.level x * D ^ t := by
  have h := wins_tail hd (rates_le D) p potential 9000
    (fun n => (potential_bounds n).1) (rates_terminal D)
    (potential_step (rates_le D) (rates_cap D)) t x
  have hu := (potential_bounds (p.level x)).2.1
  rw [Nat.max_eq_right hk] at hu
  have h' := Nat.le_trans h (Nat.mul_le_mul_right _ hu)
  rw [Nat.mul_comm (2 ^ t), Nat.mul_assoc 9000, Nat.mul_assoc 25000] at h'
  rw [Nat.mul_assoc 9, Nat.mul_assoc 25]
  omega

end RobustSunflowerC6.Tail
