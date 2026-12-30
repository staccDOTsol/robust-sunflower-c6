/-
The finite cover step for rational spread parameters, using only Lean core.

The outer lists are indexed families, so repeated edges are allowed. A set
queried in the spread inequality is a list without repeated vertices. All
containment tests ignore order. The numerator and denominator of q = a/b
are natural numbers. The cover inequalities even hold outside 0 < a < b.
-/

set_option autoImplicit false

namespace RobustSunflowerC6

variable {α : Type} [DecidableEq α]

/-- Number of members of F containing u. -/
def degree (F : List (List α)) (u : List α) : Nat :=
  (F.filter fun s => decide (u ⊆ s)).length

/-- Number of members of the cover contained in s. -/
def hits (U : List (List α)) (s : List α) : Nat :=
  (U.filter fun u => decide (u ⊆ s)).length

/-- Pointwise spread with denominators cleared. -/
def QSpread (a b : Nat) (F : List (List α)) : Prop :=
  ∀ u : List α, u.Nodup → degree F u * b ^ u.length ≤ a ^ u.length * F.length

def Covers (U F : List (List α)) : Prop :=
  ∀ s ∈ F, ∃ u ∈ U, u ⊆ s

/-- Adding one edge increases the column sum by its number of hits. -/
theorem incidence_cons (F U : List (List α)) (s : List α) :
    (U.map (degree (s :: F))).sum = (U.map (degree F)).sum + hits U s := by
  induction U with
  | nil => rfl
  | cons u U ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    unfold degree hits
    rw [← List.countP_eq_length_filter, List.countP_cons,
      ← List.countP_eq_length_filter (l := u :: U), List.countP_cons,
      List.countP_eq_length_filter, List.countP_eq_length_filter]
    rw [Nat.add_add_add_comm]
    exact congrArg (Nat.add _) (Nat.add_comm _ _)

/-- Double counting the matrix with entries [u ⊆ s]. -/
theorem incidence_sum (F U : List (List α)) :
    (U.map (degree F)).sum = (F.map (hits U)).sum := by
  induction F with
  | nil =>
    induction U with
    | nil => rfl
    | cons u U ih =>
      rw [List.map_cons, List.sum_cons, ih]
      rfl
  | cons s F ih =>
    rw [incidence_cons, ih, List.map_cons, List.sum_cons, Nat.add_comm]

/-- The lower estimate for the incidence count, including r-fold covers. -/
theorem incidence_lower (F U : List (List α)) (r : Nat)
    (hc : ∀ s ∈ F, r ≤ hits U s) :
    r * F.length ≤ (U.map (degree F)).sum := by
  rw [incidence_sum]
  induction F with
  | nil => exact Nat.le_refl 0
  | cons s F ih =>
    rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.add_comm]
    exact Nat.add_le_add (hc s List.mem_cons_self)
      (ih fun t ht => hc t (List.mem_cons_of_mem s ht))

/-- The upper estimate at the common denominator b^d. The exponent d
only needs to bound the sizes of the covering sets. -/
theorem incidence_upper (a b d : Nat) (F U : List (List α))
    (hs : QSpread a b F) (hu : ∀ u ∈ U, u.Nodup ∧ u.length ≤ d) :
    (U.map (degree F)).sum * b ^ d ≤
      (U.map fun u => a ^ u.length * b ^ (d - u.length)).sum * F.length := by
  induction U with
  | nil =>
    rw [List.map_nil, List.map_nil, List.sum_nil, Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | cons u U ih =>
    obtain ⟨hnd, hle⟩ := hu u List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.add_mul]
    refine Nat.add_le_add ?_ (ih fun v hv => hu v (List.mem_cons_of_mem u hv))
    calc
      degree F u * b ^ d
          = degree F u * b ^ u.length * b ^ (d - u.length) := by
              rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle]
      _ ≤ a ^ u.length * F.length * b ^ (d - u.length) :=
          Nat.mul_le_mul_right _ (hs u hnd)
      _ = a ^ u.length * b ^ (d - u.length) * F.length := Nat.mul_right_comm _ _ _

/-- Every r-fold cover has total q-cost at least r. -/
theorem q_spread_multicover_cost (a b d r : Nat) (F U : List (List α))
    (hF : 0 < F.length) (hs : QSpread a b F)
    (hc : ∀ s ∈ F, r ≤ hits U s) (hu : ∀ u ∈ U, u.Nodup ∧ u.length ≤ d) :
    r * b ^ d ≤ (U.map fun u => a ^ u.length * b ^ (d - u.length)).sum := by
  apply Nat.le_of_mul_le_mul_right _ hF
  rw [Nat.mul_right_comm r]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (incidence_lower F U r hc))
    (incidence_upper a b d F U hs hu)

/-- Every cover has total q-cost at least one, from the per-set inequalities
and the actual containment witnesses. -/
theorem q_spread_cover_cost_ge_one (a b d : Nat) (F U : List (List α))
    (hF : 0 < F.length) (hs : QSpread a b F)
    (hc : Covers U F) (hu : ∀ u ∈ U, u.Nodup ∧ u.length ≤ d) :
    b ^ d ≤ (U.map fun u => a ^ u.length * b ^ (d - u.length)).sum := by
  have hhit : ∀ s ∈ F, 1 ≤ hits U s := by
    intro s hs'
    obtain ⟨u, hu', hus⟩ := hc s hs'
    exact List.length_filter_pos_iff.mpr ⟨u, hu', decide_eq_true hus⟩
  have h := q_spread_multicover_cost a b d 1 F U hF hs hhit hu
  rw [Nat.one_mul] at h
  exact h

/-! ## Extracting a dense core with a spread link -/

/-- Keep the edges through c and remove the core from each of them. -/
def link (F : List (List α)) (c : List α) : List (List α) :=
  (F.filter fun s => decide (c ⊆ s)).map fun s => s.filter fun x => decide (x ∉ c)

theorem link_length (F : List (List α)) (c : List α) :
    (link F c).length = degree F c := List.length_map _

theorem degree_nil (F : List (List α)) : degree F [] = F.length := by
  unfold degree
  rw [List.filter_eq_self.mpr (fun s _ => decide_eq_true (List.nil_subset s))]

/-- Incidences in the link lift to incidences in F for queries outside c. -/
theorem degree_link (F : List (List α)) (c u : List α) (hd : ∀ x ∈ u, x ∉ c) :
    degree (link F c) u = degree F (c ++ u) := by
  unfold degree link
  rw [List.filter_map, List.length_map, List.filter_filter]
  congr 2
  funext s
  have hu : u ⊆ (s.filter fun x => decide (x ∉ c)) ↔ u ⊆ s := by
    constructor
    · exact fun h _ hx => (List.mem_filter.mp (h hx)).1
    · exact fun h x hx => List.mem_filter.mpr ⟨h hx, decide_eq_true (hd x hx)⟩
  simp only [Function.comp_apply, hu, List.append_subset, Bool.decide_and, Bool.and_comm]

/-- The core and each residual edge are disjoint subsets of an original edge. -/
theorem link_edge (F : List (List α)) (c t : List α) (ht : t ∈ link F c) :
    (∀ x ∈ t, x ∉ c) ∧ ∃ s ∈ F, c ++ t ⊆ s ∧ t.Sublist s := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hsF, hcs⟩ := List.mem_filter.mp hs
  refine ⟨fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2, s, hsF,
    List.append_subset.mpr ⟨of_decide_eq_true hcs, ?_⟩, List.filter_sublist⟩
  exact fun _ hx => (List.mem_filter.mp hx).1

/-- A dense core is a set occurring in at least a q^|c| fraction of edges. -/
def DenseCore (a b : Nat) (F : List (List α)) (c : List α) : Prop :=
  c.Nodup ∧ a ^ c.length * F.length ≤ degree F c * b ^ c.length

theorem DenseCore.degree_pos {a b : Nat} {F : List (List α)} {c : List α}
    (hc : DenseCore a b F c) (ha : 0 < a) (hF : 0 < F.length) :
    0 < degree F c :=
  Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos ha) hF) hc.2)

/-- Always allow the empty core. Else insist on strict density so that
equality in the original size bound cannot leave only one edge. -/
def CoreCandidate (a b : Nat) (F : List (List α)) (c : List α) : Prop :=
  c.Nodup ∧ (c = [] ∨ a ^ c.length * F.length < degree F c * b ^ c.length)

theorem CoreCandidate.dense {a b : Nat} {F : List (List α)} {c : List α}
    (hc : CoreCandidate a b F c) : DenseCore a b F c := by
  refine ⟨hc.1, ?_⟩
  rcases hc.2 with h | h
  · subst c
    rw [degree_nil, List.length_nil, Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact Nat.le_refl _
  · exact Nat.le_of_lt h

/-- Strict density keeps at least two indexed edges, even at |F| = q^(-k). -/
theorem CoreCandidate.nontrivial {a b k : Nat} {F : List (List α)} {c : List α}
    (hc : CoreCandidate a b F c) (ha : 0 < a) (hab : a < b) (hle : c.length ≤ k)
    (hk : 0 < k) (hsize : b ^ k ≤ a ^ k * F.length) :
    1 < (link F c).length := by
  rw [link_length]
  rcases hc.2 with h | h
  · subst c
    rw [degree_nil]
    apply Nat.lt_of_mul_lt_mul_left (a := a ^ k)
    rw [Nat.mul_one]
    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hab (Nat.ne_of_gt hk)) hsize
  · have hl : b ^ c.length ≤ a ^ c.length * F.length := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k - c.length) ha)
      calc
        b ^ c.length * a ^ (k - c.length)
            ≤ b ^ c.length * b ^ (k - c.length) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hab) _)
        _ = b ^ k := by rw [← Nat.pow_add, Nat.add_sub_of_le hle]
        _ ≤ a ^ k * F.length := hsize
        _ = a ^ c.length * F.length * a ^ (k - c.length) := by
            rw [Nat.mul_right_comm (a ^ c.length), ← Nat.pow_add, Nat.add_sub_of_le hle]
    apply Nat.lt_of_mul_lt_mul_right (a := b ^ c.length)
    rw [Nat.one_mul]
    exact Nat.lt_of_le_of_lt hl h

omit [DecidableEq α] in
/-- A nonempty bounded set of lengths has a greatest member. -/
private theorem max_length {P : List α → Prop} (h0 : P []) (k : Nat)
    (hb : ∀ u, P u → u.length ≤ k) :
    ∃ c, P c ∧ ∀ u, P u → u.length ≤ c.length := by
  induction k with
  | zero => exact ⟨[], h0, hb⟩
  | succ k ih =>
    by_cases h : ∃ u, P u ∧ u.length = k + 1
    · obtain ⟨u, hu, heq⟩ := h
      exact ⟨u, hu, fun v hv => heq.symm ▸ hb v hv⟩
    · apply ih
      intro u hu
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hb u hu) (fun he => h ⟨u, hu, he⟩))

/-- If a query violates spread in the link, appending it gives a longer
strictly dense core. This proves spread for a longest candidate. -/
theorem spread_of_max_candidate {a b : Nat} {F : List (List α)} {c : List α}
    (hb : 0 < b) (hc : CoreCandidate a b F c)
    (hmax : ∀ u, CoreCandidate a b F u → u.length ≤ c.length) :
    QSpread a b (link F c) := by
  intro u hu
  by_cases he : u = []
  · subst u
    rw [degree_nil, List.length_nil, Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact Nat.le_refl _
  apply Nat.le_of_not_gt
  intro hv
  have hpos : 0 < degree (link F c) u :=
    Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hv)
  obtain ⟨t, ht, hut⟩ := List.length_filter_pos_iff.mp hpos
  have hd : ∀ x ∈ u, x ∉ c :=
    fun x hx => (link_edge F c t ht).1 x (of_decide_eq_true hut hx)
  rw [degree_link F c u hd, link_length] at hv
  have hnew : CoreCandidate a b F (c ++ u) := by
    refine ⟨List.nodup_append.mpr ⟨hc.1, hu, fun x hx y hy eq => hd y hy (eq ▸ hx)⟩, Or.inr ?_⟩
    rw [List.length_append, Nat.pow_add, Nat.pow_add]
    calc
      a ^ c.length * a ^ u.length * F.length
          = a ^ u.length * (a ^ c.length * F.length) := by
            rw [Nat.mul_comm (a ^ c.length), Nat.mul_assoc]
      _ ≤ a ^ u.length * (degree F c * b ^ c.length) := Nat.mul_le_mul_left _ hc.dense.2
      _ = a ^ u.length * degree F c * b ^ c.length := (Nat.mul_assoc _ _ _).symm
      _ < degree F (c ++ u) * b ^ u.length * b ^ c.length :=
          Nat.mul_lt_mul_of_pos_right hv (Nat.pow_pos hb)
      _ = degree F (c ++ u) * (b ^ c.length * b ^ u.length) := by
          rw [Nat.mul_assoc, Nat.mul_comm (b ^ u.length)]
  have hle := hmax _ hnew
  rw [List.length_append] at hle
  exact Nat.not_le_of_gt (Nat.add_lt_add_left (List.length_pos_iff.mpr he) c.length) hle

/-- A nonempty spread family with q < 1 has no common vertex. -/
theorem QSpread.no_common {a b : Nat} {F : List (List α)}
    (hs : QSpread a b F) (hab : a < b) (hF : 0 < F.length) (x : α) :
    ¬ (∀ s ∈ F, x ∈ s) := by
  intro h
  have hdeg : degree F [x] = F.length := by
    unfold degree
    apply List.length_filter_eq_length_iff.mpr
    intro s hs'
    apply decide_eq_true
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact h s hs'
  have hle := hs [x] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
  rw [hdeg, List.length_singleton, Nat.pow_one, Nat.pow_one, Nat.mul_comm F.length] at hle
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right hab hF) hle

/-- The core is exactly the intersection of the original edges containing it. -/
theorem intersection_of_spread_link {a b : Nat} {F : List (List α)} {c : List α}
    (hs : QSpread a b (link F c)) (hab : a < b) (hp : 0 < (link F c).length)
    (x : α) : x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s := by
  constructor
  · exact fun hx _ _ hcs => hcs hx
  · intro h
    by_cases hx : x ∈ c
    · exact hx
    · exfalso
      apply hs.no_common hab hp x
      intro t ht
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp ht
      obtain ⟨hm, hc⟩ := List.mem_filter.mp hs'
      exact List.mem_filter.mpr ⟨h s hm (of_decide_eq_true hc), decide_eq_true hx⟩

/-- A nonempty k-bounded family has a dense core whose link is nonempty,
(k - |c|)-bounded and q-spread. Every cover of this link costs at least one.
For k > 0 and |F| ≥ q^(-k), at least two indexed edges survive. -/
theorem exists_spread_link (a b k : Nat) (F : List (List α))
    (ha : 0 < a) (hab : a < b) (hF : 0 < F.length)
    (hk : ∀ s ∈ F, s.Nodup ∧ s.length ≤ k) :
    ∃ c, DenseCore a b F c ∧ c.length ≤ k ∧
      (∀ x : α, x ∈ c ↔ ∀ s ∈ F, c ⊆ s → x ∈ s) ∧
      0 < (link F c).length ∧
      (0 < k → b ^ k ≤ a ^ k * F.length → 1 < (link F c).length) ∧
      (∀ t ∈ link F c, t.Nodup ∧ t.length ≤ k - c.length) ∧
      QSpread a b (link F c) ∧
      ∀ (U : List (List α)) (d : Nat), Covers U (link F c) →
        (∀ u ∈ U, u.Nodup ∧ u.length ≤ d) →
        b ^ d ≤ (U.map fun u => a ^ u.length * b ^ (d - u.length)).sum := by
  have h0 : CoreCandidate a b F [] := ⟨List.nodup_nil, Or.inl rfl⟩
  have hb : ∀ u, CoreCandidate a b F u → u.length ≤ k := by
    intro u hu
    obtain ⟨s, hs, hus⟩ := List.length_filter_pos_iff.mp (hu.dense.degree_pos ha hF)
    exact Nat.le_trans (hu.1.length_le_of_subset (of_decide_eq_true hus)) (hk s hs).2
  obtain ⟨c, hc, hmax⟩ := max_length h0 k hb
  have hs := spread_of_max_candidate (Nat.lt_trans ha hab) hc hmax
  have hp : 0 < (link F c).length := by
    rw [link_length]
    exact hc.dense.degree_pos ha hF
  refine ⟨c, hc.dense, hb c hc, intersection_of_spread_link hs hab hp, hp,
    hc.nontrivial ha hab (hb c hc), ?_, hs,
    fun U d => q_spread_cover_cost_ge_one a b d _ U hp hs⟩
  intro t ht
  obtain ⟨hd, s, hmem, hsub, hts⟩ := link_edge F c t ht
  have htnd := hts.nodup (hk s hmem).1
  have hnd : (c ++ t).Nodup :=
    List.nodup_append.mpr ⟨hc.1, htnd, fun x hx y hy eq => hd y hy (eq ▸ hx)⟩
  have hle := Nat.le_trans (hnd.length_le_of_subset hsub) (hk s hmem).2
  rw [List.length_append, Nat.add_comm] at hle
  exact ⟨htnd, Nat.le_sub_of_add_le hle⟩

end RobustSunflowerC6
