/-
  Binomial loss at L = 24/5, in units of 24^(-n).
  All calculations are over natural numbers, including the two parity bases.
-/

set_option autoImplicit false

namespace RobustSunflowerC6.Tail

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def choose (n t : Nat) : Nat := factorial n / (factorial t * factorial (n - t))

def loss (n : Nat) : Nat :=
  ((List.range (n + 1)).map fun t =>
    if n / 2 < t then choose n t * 5^t * 24^(n-t) else 0).sum

private theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  simp only [choose, factorial, Nat.sub_zero, Nat.one_mul, Nat.div_self (factorial_pos n)]

private theorem choose_self (n : Nat) : choose n n = 1 := by
  simp only [choose, Nat.sub_self, factorial, Nat.mul_one, Nat.div_self (factorial_pos n)]

private theorem split_row (n t : Nat) (h : t < n)
    (h₀ : factorial n = choose n t * (factorial t * factorial (n - t)))
    (h₁ : factorial n = choose n (t+1) * (factorial (t+1) * factorial (n - (t+1)))) :
    factorial (n+1) =
      (choose n t + choose n (t+1)) * (factorial (t+1) * factorial (n+1 - (t+1))) := by
  have hs : factorial (n-t) = (n-t) * factorial (n-(t+1)) := by
    conv => lhs; rw [show n-t = n-(t+1)+1 by omega, factorial]
    rw [show n-(t+1)+1 = n-t by omega]
  calc
    factorial (n+1) = (t+1) * factorial n + (n-t) * factorial n := by
      rw [← Nat.add_mul, show t+1+(n-t) = n+1 by omega, factorial]
    _ = _ := by
      rw [Nat.add_mul (choose n t), Nat.succ_sub_succ_eq_sub]
      congr 1
      · rw [h₀, factorial]
        ac_rfl
      · rw [h₁, hs]
        ac_rfl

/-- The quotient defining each in-range binomial coefficient is exact. -/
theorem choose_spec (n t : Nat) (h : t ≤ n) :
    factorial n = choose n t * (factorial t * factorial (n - t)) := by
  induction n generalizing t with
  | zero =>
    have : t = 0 := by omega
    subst t
    decide
  | succ n ih =>
    cases t with
    | zero => simp only [choose_zero, factorial, Nat.sub_zero, Nat.one_mul]
    | succ t =>
      by_cases he : t = n
      · subst t
        simp only [choose_self, Nat.sub_self, factorial, Nat.mul_one, Nat.one_mul]
      have ht : t < n := by omega
      have hs := split_row n t ht (ih t (Nat.le_of_lt ht)) (ih (t+1) ht)
      have hp := Nat.mul_pos (factorial_pos (t+1)) (factorial_pos (n+1-(t+1)))
      have hc : choose (n+1) (t+1) = choose n t + choose n (t+1) :=
        Nat.div_eq_of_eq_mul_left hp hs
      rw [hc]
      exact hs

private theorem pascal (n t : Nat) (h : t < n) :
    choose (n+1) (t+1) = choose n t + choose n (t+1) :=
  Nat.div_eq_of_eq_mul_left
    (Nat.mul_pos (factorial_pos _) (factorial_pos _))
    (split_row n t h (choose_spec n t (Nat.le_of_lt h)) (choose_spec n (t+1) h))

private theorem map_sum_add (xs : List Nat) (f g : Nat → Nat) :
    (xs.map fun t => f t + g t).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ac_rfl

theorem choose_sum (n : Nat) : ((List.range (n + 1)).map (choose n)).sum = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hlast := ih
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, choose_self] at hlast
    have hfirst := ih
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, choose_zero, List.map_map] at hfirst
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, choose_zero,
      List.map_map, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Function.comp_apply, choose_self]
    have hm :
        (List.range n).map (choose (n + 1) ∘ Nat.succ) =
        (List.range n).map (fun t => choose n t + (choose n ∘ Nat.succ) t) :=
      List.map_congr_left fun t ht => pascal n t (List.mem_range.mp ht)
    rw [hm, map_sum_add, Nat.pow_succ]
    omega

private theorem map_sum_bound (xs : List Nat) (f g : Nat → Nat) (c : Nat)
    (h : ∀ t ∈ xs, f t ≤ g t * c) :
    (xs.map f).sum ≤ (xs.map g).sum * c := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (h t (List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- The weights decrease above the strict half-degree cutoff. -/
private theorem weight_bound (s t n : Nat) (hs : s ≤ t) (ht : t ≤ n) :
    5^t * 24^(n-t) ≤ 5^s * 24^(n-s) := by
  calc
    5^t * 24^(n-t) = 5^s * 5^(t-s) * 24^(n-t) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hs]
    _ ≤ 5^s * 24^(t-s) * 24^(n-t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by
      rw [Nat.mul_assoc, ← Nat.pow_add, show t-s+(n-t) = n-s by omega]

theorem loss_bound (n : Nat) :
    loss n ≤ 2^n * (5^(n/2+1) * 24^(n-(n/2+1))) := by
  rw [← choose_sum]
  apply map_sum_bound
  intro t ht
  split
  · rename_i h
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (weight_bound _ t n h (Nat.le_of_lt_succ (List.mem_range.mp ht)))
  · exact Nat.zero_le _

private theorem scalar_step (n : Nat) (h : 128 ≤ n)
    (ih : 16 * n * n * 2^n * 5^(n/2+1) ≤ 24^(n/2+1)) :
    16 * (n+2) * (n+2) * 2^(n+2) * 5^((n+2)/2+1) ≤ 24^((n+2)/2+1) := by
  have hg : 20*(n+2)*(n+2) ≤ 24*n*n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  rw [show (n+2)/2+1 = (n/2+1)+1 by omega, Nat.pow_succ 24, Nat.pow_succ 5,
    Nat.pow_add 2 n 2]
  calc
    _ = 20*(n+2)*(n+2) * (16 * 2^n * 5^(n/2+1)) := by
      rw [show (20 : Nat) = 2^2 * 5 by decide]
      ac_rfl
    _ ≤ 24*n*n * (16 * 2^n * 5^(n/2+1)) := Nat.mul_le_mul_right _ hg
    _ = 16 * n * n * 2^n * 5^(n/2+1) * 24 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ ih

private theorem scalar_bound (n : Nat) (h : 128 ≤ n) :
    16 * n * n * 2^n * 5^(n/2+1) ≤ 24^(n/2+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h₀ : n = 128
    · subst n
      decide
    by_cases h₁ : n = 129
    · subst n
      decide
    have hp : 128 ≤ n-2 := by omega
    have hs := scalar_step (n-2) hp (ih (n-2) (by omega) hp)
    rw [show n-2+2 = n by omega] at hs
    exact hs

/-- For every n ≥ 128, the exact binomial loss divided by 24^n
    is at most 1/(16 n²). -/
theorem loss_high (n : Nat) (h : 128 ≤ n) : 16 * n * n * loss n ≤ 24^n := by
  calc
    _ ≤ 16 * n * n * (2^n * (5^(n/2+1) * 24^(n-(n/2+1)))) :=
      Nat.mul_le_mul_left _ (loss_bound n)
    _ = 16 * n * n * 2^n * 5^(n/2+1) * 24^(n-(n/2+1)) := by
      simp only [Nat.mul_assoc]
    _ ≤ 24^(n/2+1) * 24^(n-(n/2+1)) := Nat.mul_le_mul_right _ (scalar_bound n h)
    _ = _ := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]

end RobustSunflowerC6.Tail
