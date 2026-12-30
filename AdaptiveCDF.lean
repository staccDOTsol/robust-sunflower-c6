/-
Adaptive lower bound for the completion CDF in certify_robust_sf_c6.py.
All arithmetic is exact. The DP uses scale d^t and the process uses D^t.
-/
set_option autoImplicit false

namespace RobustSunflowerC6.Adaptive

/-- Minimum over the complete interval [0,n], including both endpoints. -/
def least (v : Nat → Nat) : Nat → Nat
  | 0 => v 0
  | n + 1 => min (least v n) (v (n + 1))

theorem least_le {v : Nat → Nat} {i n : Nat} (h : i ≤ n) : least v n ≤ v i := by
  induction n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h, least]
    exact Nat.le_refl _
  | succ n ih =>
    rw [least]
    rcases Nat.lt_or_eq_of_le h with hi | hi
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih (Nat.le_of_lt_succ hi))
    · rw [hi]
      exact Nat.min_le_right _ _

theorem le_least {v : Nat → Nat} {a n : Nat} (h : ∀ i, i ≤ n → a ≤ v i) :
    a ≤ least v n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    exact Nat.le_min_of_le_of_le (ih fun i hi => h i (Nat.le_succ_of_le hi))
      (h _ (Nat.le_refl _))

/-- Levels 0 and 1 use the same final geometric phase. -/
def retry (r : Nat → Nat) (l : Nat) : Nat := if l ≤ 1 then r 0 else r l

/-- Lower bound after a successful step. The last phase finishes immediately. -/
def advance (d t : Nat) (v : Nat → Nat) (l : Nat) : Nat :=
  if l ≤ 1 then d ^ t else least v (l / 2)

/-- Numerator of the worst completion probability by time t. -/
def cdf (d : Nat) (r : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | t + 1 => fun l =>
    retry r l * cdf d r t l + (d - retry r l) * advance d t (cdf d r t) l

theorem cdf_step (d : Nat) (r : Nat → Nat) (t l : Nat) :
    cdf d r (t + 1) l = retry r l * cdf d r t l +
      (d - retry r l) * advance d t (cdf d r t) l := rfl

variable {d D : Nat} {r : Nat → Nat}

private theorem retry_le (hr : ∀ l, r l ≤ d) (l : Nat) : retry r l ≤ d := by
  unfold retry
  split <;> exact hr _

/-- Both final levels have CDF 1 - (r(0)/d)^t. -/
theorem cdf_terminal (hr : r 0 ≤ d) (t : Nat) {l : Nat} (hl : l ≤ 1) :
    cdf d r t l + r 0 ^ t = d ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cdf_step, retry, ite_eq_left hl, advance, ite_eq_left hl, Nat.pow_succ', Nat.pow_succ',
        Nat.add_right_comm, ← Nat.mul_add, ih, ← Nat.add_mul, Nat.add_sub_of_le hr]

private theorem step_bounds {t l : Nat} (hr : ∀ i, r i ≤ d)
    (h : cdf d r t l ≤ advance d t (cdf d r t) l) :
    d * cdf d r t l ≤ cdf d r (t + 1) l ∧
    cdf d r (t + 1) l ≤ d * advance d t (cdf d r t) l := by
  rw [cdf_step]
  have eq (x : Nat) : retry r l * x + (d - retry r l) * x = d * x := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (retry_le hr l)]
  exact ⟨Nat.le_trans (Nat.le_of_eq (eq _).symm) (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _),
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) (Nat.le_of_eq (eq _))⟩

/-- Progress dominates retry even when the minimizing child changes with the horizon. -/
theorem cdf_bounds (hr : ∀ i, r i ≤ d) (t : Nat) :
    ∀ l, cdf d r t l ≤ advance d t (cdf d r t) l ∧
      advance d t (cdf d r t) l ≤ d ^ t := by
  induction t with
  | zero =>
    intro l
    refine ⟨Nat.zero_le _, ?_⟩
    unfold advance
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (least_le (Nat.zero_le _)) (Nat.zero_le _)
  | succ t ih =>
    have step (i : Nat) := step_bounds hr (ih i).1
    intro l
    unfold advance
    split
    · rw [Nat.pow_succ']
      exact ⟨Nat.le_trans (step l).2 (Nat.mul_le_mul_left _ (ih l).2), Nat.le_refl _⟩
    · rename_i hl
      constructor
      · apply Nat.le_trans (step l).2
        rw [advance, ite_eq_right hl]
        exact le_least fun i hi =>
          Nat.le_trans (Nat.mul_le_mul_left _ (least_le hi)) (step i).1
      · rw [Nat.pow_succ']
        exact Nat.le_trans (least_le (Nat.zero_le _))
          (Nat.le_trans (step 0).2 (Nat.mul_le_mul_left _ (ih 0).2))

theorem cdf_mono_time (hr : ∀ i, r i ≤ d) (t l : Nat) :
    d * cdf d r t l ≤ cdf d r (t + 1) l :=
  (step_bounds hr (cdf_bounds hr t l).1).1

/-- Each state has D equiprobable outcomes, counted with multiplicity.
    A retry can change the state but preserves its level. Progress can finish
    (none), or choose any legal child. States may record the entire history. -/
structure Process (σ : Type) (D d : Nat) (r : Nat → Nat) where
  level : σ → Nat
  stay : σ → List σ
  go : σ → List (Option σ)
  size : ∀ x, (stay x).length + (go x).length = D
  mass : ∀ x, d * (stay x).length ≤ D * retry r (level x)
  same : ∀ x y, y ∈ stay x → level y = level x
  half : ∀ x y, some y ∈ go x → 1 < level x ∧ level y ≤ level x / 2

variable {σ : Type}

def score (D t : Nat) (w : σ → Nat) : Option σ → Nat
  | none => D ^ t
  | some y => w y

/-- Number of D-ary outcome strings leading to completion by time t. -/
def wins (p : Process σ D d r) : Nat → σ → Nat
  | 0 => fun _ => 0
  | t + 1 => fun x =>
    ((p.stay x).map (wins p t)).sum + ((p.go x).map (score D t (wins p t))).sum

private theorem sum_upper {α : Type} {f : α → Nat} {a : Nat} {xs : List α}
    (h : ∀ y, f y ≤ a) : (xs.map f).sum ≤ xs.length * a := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x) ih

/-- The complement D^t - wins is an exact count. -/
theorem wins_le (p : Process σ D d r) (t : Nat) : ∀ x, wins p t x ≤ D ^ t := by
  induction t with
  | zero => intro x; exact Nat.zero_le _
  | succ t ih =>
    intro x
    have hg : ∀ y, score D t (wins p t) y ≤ D ^ t := by
      intro y
      cases y with
      | none => exact Nat.le_refl _
      | some y => exact ih y
    apply Nat.le_trans (Nat.add_le_add
      (sum_upper (xs := p.stay x) ih) (sum_upper (xs := p.go x) hg))
    rw [← Nat.add_mul, p.size, Nat.pow_succ']
    exact Nat.le_refl _

private theorem sum_lower {α : Type} {f : α → Nat} {w a : Nat} {xs : List α}
    (h : ∀ y ∈ xs, a ≤ w * f y) : xs.length * a ≤ w * (xs.map f).sum := by
  induction xs with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem mix {b a x y : Nat} (hb : b ≤ d) (ha : a ≤ D)
    (hm : d * a ≤ D * b) (hxy : x ≤ y) :
    D * (b * x + (d - b) * y) ≤ d * (a * x + (D - a) * y) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have eq {m n : Nat} (h : m ≤ n) :
      m * x + (n - m) * (x + z) = n * x + (n - m) * z := by
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le h]
  rw [eq hb, eq ha, Nat.mul_add, Nat.mul_add d, Nat.mul_left_comm D d x]
  apply Nat.add_le_add_left
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_sub, Nat.mul_sub, Nat.mul_comm D d]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hm _)

/-- Soundness against arbitrary adaptive retry rates and child distributions.
    For positive d,D this says cdf(t,l)/d^t ≤ wins(t,x)/D^t at l = level(x). -/
theorem cdf_sound (hr : ∀ i, r i ≤ d) (p : Process σ D d r) (t : Nat) :
    ∀ x, D ^ t * cdf d r t (p.level x) ≤ d ^ t * wins p t x := by
  induction t with
  | zero => intro x; exact Nat.le_refl _
  | succ t ih =>
    intro x
    let l := p.level x
    let v := cdf d r t
    have stay_lb : (p.stay x).length * (D ^ t * v l) ≤
        d ^ t * ((p.stay x).map (wins p t)).sum := by
      apply sum_lower
      intro y hy
      have h := ih y
      rw [p.same x y hy] at h
      exact h
    have go_lb : (p.go x).length * (D ^ t * advance d t v l) ≤
        d ^ t * ((p.go x).map (score D t (wins p t))).sum := by
      apply sum_lower
      intro y hy
      cases y with
      | none =>
        rw [score, Nat.mul_comm (d ^ t)]
        exact Nat.mul_le_mul_left _ (cdf_bounds hr t l).2
      | some y =>
        obtain ⟨hl, hi⟩ := p.half x y hy
        rw [advance, ite_eq_right (Nat.not_le_of_lt hl)]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (least_le hi)) (ih y)
    have sz := p.size x
    have ha : (p.stay x).length ≤ D := Nat.le.intro sz
    have hm := mix (retry_le hr l) ha (p.mass x) (cdf_bounds hr t l).1
    have sub : D - (p.stay x).length = (p.go x).length := Nat.sub_eq_of_eq_add' sz.symm
    rw [sub] at hm
    rw [Nat.pow_succ D, Nat.mul_assoc, cdf_step]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hm)
    rw [Nat.mul_left_comm (D ^ t) d, Nat.mul_add (D ^ t),
        Nat.mul_left_comm (D ^ t) (p.stay x).length,
        Nat.mul_left_comm (D ^ t) (p.go x).length, Nat.pow_succ' (m := d),
        Nat.mul_assoc d (d ^ t), wins]
    change _ ≤ d * (d ^ t * (_ + _))
    rw [Nat.mul_add (d ^ t)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add stay_lb go_lb)

theorem least_attained (v : Nat → Nat) (n : Nat) :
    ∃ i, i ≤ n ∧ least v n = v i := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ n ih =>
    rw [least]
    rcases Nat.le_total (least v n) (v (n+1)) with h | h
    · obtain ⟨i, hi, hv⟩ := ih
      exact ⟨i, Nat.le_succ_of_le hi, (Nat.min_eq_left h).trans hv⟩
    · exact ⟨n + 1, Nat.le_refl _, Nat.min_eq_right h⟩

/-- The complement has the same two weights, without truncated subtraction loss. -/
theorem cdf_complement (hr : ∀ i, r i ≤ d) (t l : Nat) :
    d ^ (t + 1) - cdf d r (t + 1) l =
      retry r l * (d ^ t - cdf d r t l) +
      (d - retry r l) * (d ^ t - advance d t (cdf d r t) l) := by
  obtain ⟨h, h'⟩ := cdf_bounds hr t l
  apply Nat.sub_eq_of_eq_add
  rw [cdf_step, Nat.add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add,
      Nat.sub_add_cancel (Nat.le_trans h h'), Nat.sub_add_cancel h',
      ← Nat.add_mul, Nat.add_sub_of_le (retry_le hr l), Nat.pow_succ']

/-- A local potential inequality for every legal transition implies a global
    2^(-t) bound on the complement of the adaptive CDF. -/
theorem cdf_tail (hr : ∀ i, r i ≤ d) (P : Nat → Nat) (s : Nat)
    (hp : ∀ n, s ≤ P n) (h0 : 2 * r 0 ≤ d)
    (hstep : ∀ n, 2 ≤ n → ∀ m, m ≤ n / 2 →
      2 * (r n * P n + (d - r n) * P m) ≤ d * P n) (t : Nat) :
    ∀ l, 2 ^ t * s * (d ^ t - cdf d r t l) ≤ P l * d ^ t := by
  induction t with
  | zero =>
    intro l
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_zero, Nat.mul_one, show cdf d r 0 l = 0 from rfl,
        Nat.sub_zero, Nat.mul_one]
    exact hp l
  | succ t ih =>
    intro l
    have child : ∃ q, 2 ^ t * s * (d ^ t - advance d t (cdf d r t) l) ≤ q * d ^ t ∧
        2 * (retry r l * P l + (d - retry r l) * q) ≤ d * P l := by
      unfold retry advance
      split
      · refine ⟨0, ?_, ?_⟩
        · rw [Nat.sub_self, Nat.mul_zero]
          exact Nat.zero_le _
        · rw [Nat.mul_zero, Nat.add_zero, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ h0
      · rename_i hl
        obtain ⟨m, hm, hmin⟩ := least_attained (cdf d r t) (l / 2)
        rw [hmin]
        exact ⟨P m, ih m, hstep l (Nat.lt_of_not_ge hl) m hm⟩
    obtain ⟨q, hq, hpot⟩ := child
    rw [cdf_complement hr, Nat.pow_succ' (m := 2), Nat.mul_assoc 2 (2 ^ t) s, Nat.mul_assoc 2,
        Nat.mul_add (2 ^ t * s), Nat.mul_left_comm (2 ^ t * s) (retry r l),
        Nat.mul_left_comm (2 ^ t * s) (d - retry r l)]
    apply Nat.le_trans (Nat.mul_le_mul_left 2
      (Nat.add_le_add (Nat.mul_le_mul_left _ (ih l)) (Nat.mul_le_mul_left _ hq)))
    rw [← Nat.mul_assoc (retry r l), ← Nat.mul_assoc (d - retry r l),
        ← Nat.add_mul, ← Nat.mul_assoc, Nat.pow_succ', Nat.mul_left_comm (P l) d,
        ← Nat.mul_assoc d]
    exact Nat.mul_le_mul_right _ hpot

/-- For positive D and s the adaptive process fails by time t with
    probability at most P(level x)/(s * 2^t). -/
theorem wins_tail (hd : 0 < d) (hr : ∀ i, r i ≤ d) (p : Process σ D d r)
    (P : Nat → Nat) (s : Nat) (hp : ∀ n, s ≤ P n) (h0 : 2 * r 0 ≤ d)
    (hstep : ∀ n, 2 ≤ n → ∀ m, m ≤ n / 2 →
      2 * (r n * P n + (d - r n) * P m) ≤ d * P n)
    (t : Nat) (x : σ) :
    2 ^ t * s * (D ^ t - wins p t x) ≤ P (p.level x) * D ^ t := by
  have hc : d ^ t * (D ^ t - wins p t x) ≤ D ^ t * (d ^ t - cdf d r t (p.level x)) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm (d ^ t) (D ^ t)]
    exact Nat.sub_le_sub_left (cdf_sound hr p t x) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hd (n := t))
  rw [Nat.mul_assoc, Nat.mul_comm _ (d ^ t)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
  rw [Nat.mul_left_comm, Nat.mul_right_comm (P (p.level x)), Nat.mul_comm _ (D ^ t)]
  exact Nat.mul_le_mul_left _ (cdf_tail hr P s hp h0 hstep t (p.level x))

end RobustSunflowerC6.Adaptive
