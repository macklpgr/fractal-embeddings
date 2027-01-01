import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Order.Compact

/-!
The end of Lemma 3 and the multiplicity argument of Lemma 4. Words,
not their images, are counted. No separation of the source is used.
-/

noncomputable section
namespace Delayed.Collision

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only inverse images of spheres by nonconstant affine maps are
    needed from the general quadric estimate. -/
def Sparse (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} (u : I → X) (cap : ℕ) : Prop :=
  ∀ (s : Finset I) (L : X →ₗ[ℝ] E) (t : E) (r : ℝ), L ≠ 0 →
    (∀ i ∈ s, ‖L (u i) + t‖ = r) → s.card ≤ cap

section Counting

variable {D R : Type}

/-- A macro-letter stands for a complete q-symbol source string.
    For each affine sphere one such macro-letter is missed in full.
    This is where the uniform cylinder-avoidance argument in Lemma 3
    is used, before any counting takes place. -/
structure Blocks (X E D : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : Set X
  A : D → X ≃ₗ[ℝ] X
  b : D → X
  stable : ∀ a x, x ∈ K → A a x + b a ∈ K
  avoid : ∀ (L : X →ₗ[ℝ] E) (t : E) (r : ℝ), L ≠ 0 →
    ∃ a : D, ∀ x ∈ K, ‖L (A a x + b a) + t‖ ≠ r

namespace Blocks

variable (B : Blocks X E D)

lemma precompose (a : D) (L : X →ₗ[ℝ] E) (hL : L ≠ 0) :
    L.comp (B.A a).toLinearMap ≠ 0 := by
  intro h
  apply hL
  ext x
  obtain ⟨y,rfl⟩ := (B.A a).surjective x
  exact DFunLike.congr_fun h y

/-- Every macro-letter but one can cost a full surviving subtree.
    The fibres are counted in the address set, even with exact overlaps. -/
lemma extend [Fintype D] {I : Type} {u : I → X} (inside : ∀ i, u i ∈ B.K)
    {cap : ℕ} (sparse : Sparse E u cap) :
    Sparse E (fun z : D × I => B.A z.1 (u z.2) + B.b z.1)
      ((Fintype.card D - 1) * cap) := by
  classical
  intro s L t r hL sphere
  obtain ⟨a, ha⟩ := B.avoid L t r hL
  let allowed := Finset.univ.erase a
  have maps : Set.MapsTo Prod.fst (↑s : Set (D × I)) (↑allowed : Set D) := by
    rintro ⟨d,i⟩ hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro he
    change d = a at he
    subst d
    exact ha (u i) (inside i) (sphere (a,i) hi)
  rw [Finset.card_eq_sum_card_fiberwise maps]
  have fiber : ∀ d : D, (s.filter (fun z => z.1 = d)).card ≤ cap := by
    intro d
    let row := s.filter (fun z => z.1 = d)
    have inj : Set.InjOn Prod.snd (↑row : Set (D × I)) := by
      intro x hx y hy h
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h
    change row.card ≤ cap
    rw [← Finset.card_image_of_injOn inj]
    refine sparse _ _ (L (B.b d) + t) r (B.precompose d L hL) ?_
    intro i hi
    obtain ⟨⟨d',i'⟩, hx, he⟩ := Finset.mem_image.mp hi
    obtain ⟨hmem,hd⟩ := Finset.mem_filter.mp hx
    change d' = d at hd
    change i' = i at he
    subst d'
    subst i'
    have h := sphere (d,i) hmem
    change ‖L (B.A d (u i) + B.b d) + t‖ = r at h
    rw [map_add, add_assoc] at h
    exact h
  calc
    _ ≤ ∑ _ ∈ allowed, cap := Finset.sum_le_sum fun d _ => fiber d
    _ = _ := by
      simp [allowed, Finset.card_erase_of_mem]

/-- n full blocks followed by a remainder address in R. -/
def Words (D R : Type) : ℕ → Type
  | 0 => R
  | n+1 => D × Words D R n

def point (base : R → X) : (n : ℕ) → Words D R n → X
  | 0 => base
  | n+1 => fun z : D × Words D R n => B.A z.1 (point base n z.2) + B.b z.1

lemma point_inside {base : R → X} (hb : ∀ i, base i ∈ B.K) (n : ℕ)
    (u : Words D R n) : B.point base n u ∈ B.K := by
  induction n with
  | zero => exact hb u
  | succ n ih => exact B.stable _ _ (ih _)

/-- Exact integral cap, with no assumption that n is already large.
    For n = 0 the bound is the entire remainder alphabet. -/
theorem count [Fintype D] [Fintype R] {base : R → X} (hb : ∀ i, base i ∈ B.K)
    (n : ℕ) : Sparse E (B.point base n) ((Fintype.card D - 1)^n * Fintype.card R) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    intro s _ _ _ _ _
    exact Finset.card_le_univ (α := R) s
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact B.extend (B.point_inside hb n) ih

end Blocks
end Counting


section Multiplicity

variable {I J P : Type} [TopologicalSpace P]

/-- The index i is a binary extension and j is a possible target suffix.
    The map value child p i j is evaluated at the *one* source point x₀.
    Thus the bound below also applies to diameter in the uniform norm. -/
structure Data (X E I J P : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] where
  u : I → X
  L : P → X →ₗ[ℝ] E
  t : P → E
  score : P → ℝ
  same_score : ∀ p q, L p = L q → score p = score q
  score_cont : Continuous score
  β : J → ℝ
  g : J → E → E
  sim : ∀ j a b, dist (g j a) (g j b) = β j * dist a b
  child : I → J → P → E
  continuous : ∀ i j, Continuous (child i j)
  identity : ∀ i j p, L p (u i) + t p = g j (child i j p)

namespace Data
variable (D : Data X E I J P)

def commonRatio (s : Finset I) (w : I → J) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, D.β (w i) = D.β (w j)

def coincide (s : Finset I) (w : I → J) (p : P) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, D.child i (w i) p = D.child j (w j) p

/-- All parents with the same sufficiently large exact collision have
    literally the same linear part, not just the same norm. -/
theorem derivative_unique {cap : ℕ} (sparse : Sparse E D.u cap)
    {s : Finset I} (large : cap < s.card) {w : I → J} (common : D.commonRatio s w)
    {p q : P} (hp : D.coincide s w p) (hq : D.coincide s w q) :
    D.L p = D.L q := by
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.zero_le cap |>.trans_lt large)
  by_contra hh
  refine large.not_ge (sparse s (D.L p - D.L q) (D.t p - D.t q)
    (D.β (w k) * dist (D.child k (w k) p) (D.child k (w k) q)) (sub_ne_zero.mpr hh) ?_)
  intro i hi
  rw [LinearMap.sub_apply, ← add_sub_add_comm, ← dist_eq_norm,
      D.identity i (w i) p, D.identity i (w i) q, D.sim,
      common i hi k hk, hp i hi k hk, hq i hi k hk]



/-- A single finite set of excluded scores for every choice of word
    subset and suffix assignment at this length. -/
theorem finite_scores [Fintype I] [Fintype J] {cap : ℕ} (sparse : Sparse E D.u cap) :
    ∃ S : Finset ℝ, ∀ s w p, cap < s.card → D.commonRatio s w →
      D.coincide s w p → D.score p ∈ S := by
  classical
  have single : ∀ s : Finset I, ∀ w : I → J, ∃ c : ℝ, ∀ p,
      cap < s.card → D.commonRatio s w → D.coincide s w p → D.score p = c := by
    intro s w
    by_cases h : ∃ p, D.coincide s w p
    · obtain ⟨p, hp⟩ := h
      exact ⟨D.score p, fun q hl hr hq =>
        D.same_score q p (D.derivative_unique sparse hl hr hq hp)⟩
    · exact ⟨0, fun p _ _ hp => (h ⟨p, hp⟩).elim⟩
  choose c hc using single
  refine ⟨Finset.univ.image (fun z : Finset I × (I → J) => c z.1 z.2), ?_⟩
  intro s w p hl hr hp
  exact Finset.mem_image.mpr ⟨(s,w), Finset.mem_univ _, (hc s w p hl hr hp).symm⟩

/-- A continuous substitute for diameter, avoiding any choice of
    maximizing pair depending on the parent. -/
def spread (s : Finset I) (w : I → J) (p : P) :=
  ∑ i ∈ s, ∑ j ∈ s, dist (D.child i (w i) p) (D.child j (w j) p)

theorem spread_cont (s : Finset I) (w : I → J) : Continuous (D.spread s w) := by
  exact continuous_finsetSum s (fun i _ => continuous_finsetSum s fun j _ =>
    (D.continuous i (w i)).dist (D.continuous j (w j)))

theorem spread_pos {s : Finset I} {w : I → J} {p : P} (h : ¬ D.coincide s w p) :
    0 < D.spread s w p := by
  unfold coincide at h
  push Not at h
  obtain ⟨i, hi, j, hj, hne⟩ := h
  have hd := dist_pos.mpr hne
  exact hd.trans_le (le_trans (Finset.single_le_sum
    (s := s) (f := fun k => dist (D.child i (w i) p) (D.child k (w k) p))
    (fun _ _ => dist_nonneg) hj) (Finset.single_le_sum
    (s := s) (f := fun a => ∑ k ∈ s, dist (D.child a (w a) p) (D.child k (w k) p))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => dist_nonneg)) hi))

theorem spread_small {s : Finset I} {w : I → J} {p : P} {δ : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, dist (D.child i (w i) p) (D.child j (w j) p) ≤ δ) :
    D.spread s w p ≤ (s.card : ℝ) * s.card * δ := by
  have hle : D.spread s w p ≤ ∑ _ ∈ s, ∑ _ ∈ s, δ :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h i hi j hj
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hle

/-- If exact coincidence is impossible on a compact family, there is
    a positive threshold that rules out approximate coincidence. -/
theorem one_list (s : Finset I) (w : I → J) {K : Set P}
    (compact : IsCompact K) (no : ∀ p ∈ K, ¬ D.coincide s w p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K,
      ¬ (∀ i ∈ s, ∀ j ∈ s, dist (D.child i (w i) p) (D.child j (w j) p) ≤ δ) := by
  by_cases nonempty : K.Nonempty
  · obtain ⟨p, hp, hmin⟩ :=
      compact.exists_isMinOn nonempty (D.spread_cont s w).continuousOn
    have hpos := D.spread_pos (no p hp)
    let N := (s.card : ℝ) * s.card
    have hn : 0 ≤ N := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hden : 0 < N + 1 := by positivity
    let δ := D.spread s w p / (N+1)
    have hd : 0 < δ := div_pos hpos hden
    refine ⟨δ, hd, ?_⟩
    intro q hq h
    have hsmall : D.spread s w p ≤ N * δ := (hmin hq).trans (D.spread_small h)
    have heq : δ * (N+1) = D.spread s w p := div_mul_cancel₀ _ hden.ne'
    linarith
  · exact ⟨1, zero_lt_one, fun p hp => (nonempty ⟨p,hp⟩).elim⟩

variable [Fintype I] [Fintype J] [Nonempty J]

/-- Uniform quantitative conclusion of Lemma 4 for a finite list of
    possible suffixes. Everything is simultaneous in the parent, the
    subset of extensions and the assignment of target suffixes. -/
theorem multiplicity {cap : ℕ} (sparse : Sparse E D.u cap)
    {K : Set P} (compact : IsCompact K) :
    ∃ S : Finset ℝ, ∀ U : Set ℝ, IsOpen U → (↑S : Set ℝ) ⊆ U →
      ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, D.score p ∉ U →
        ∀ (s : Finset I) (w : I → J), D.commonRatio s w →
        (∀ i ∈ s, ∀ j ∈ s, dist (D.child i (w i) p) (D.child j (w j) p) ≤ δ) →
        s.card ≤ cap := by
  classical
  obtain ⟨S, hS⟩ := D.finite_scores sparse
  refine ⟨S, ?_⟩
  intro U ho hU
  have hcompact := compact.diff (ho.preimage D.score_cont)
  have per : ∀ z : Finset I × (I → J), ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ K, D.score p ∉ U → D.commonRatio z.1 z.2 →
      (∀ i ∈ z.1, ∀ j ∈ z.1, dist (D.child i (z.2 i) p) (D.child j (z.2 j) p) ≤ δ) →
      z.1.card ≤ cap := by
    rintro ⟨s, w⟩
    by_cases h : cap < s.card ∧ D.commonRatio s w
    · obtain ⟨δ, hd, hno⟩ := D.one_list s w hcompact
        (fun p hp heq => hp.2 (hU (hS s w p h.1 h.2 heq)))
      exact ⟨δ, hd, fun p hp he _ hc => (hno p ⟨hp, he⟩ hc).elim⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ hw _ => le_of_not_gt fun hl => h ⟨hl, hw⟩⟩
  choose threshold spec using per
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ threshold Finset.univ_nonempty
  refine ⟨threshold z, (spec z).1, ?_⟩
  intro p hp he s w hw hc
  exact (spec (s,w)).2 p hp he hw (fun i hi j hj =>
    (hc i hi j hj).trans (hz (s,w) (Finset.mem_univ _)))

end Data
end Multiplicity


/-- End-to-end version from one missed cylinder per affine sphere.
    The index z comprises n full macro-letters and one final remainder.
    The finite type instance may use any ordering of those addresses. -/
theorem block_multiplicity {D R J P : Type} [Fintype D] [Fintype R] [Fintype J] [Nonempty J]
    [TopologicalSpace P] (B : Blocks X E D) (n : ℕ) [Fintype (Blocks.Words D R n)]
    (base : R → X) (hb : ∀ i, base i ∈ B.K)
    (A : Data X E (Blocks.Words D R n) J P) (agree : A.u = B.point base n)
    {K : Set P} (compact : IsCompact K) :
    ∃ S : Finset ℝ, ∀ U : Set ℝ, IsOpen U → (↑S : Set ℝ) ⊆ U →
      ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, A.score p ∉ U →
        ∀ (s : Finset (Blocks.Words D R n)) (w : Blocks.Words D R n → J),
        A.commonRatio s w →
        (∀ i ∈ s, ∀ j ∈ s, dist (A.child i (w i) p) (A.child j (w j) p) ≤ δ) →
        s.card ≤ (Fintype.card D - 1)^n * Fintype.card R := by
  apply A.multiplicity _ compact
  rw [agree]
  exact B.count hb n

/-! A short-block stress test. The two source maps are x/4 and 1-x/4.
    The targets are y/3 and 1-y/3. Both equalities hold for every t
    although the slope of the parent varies with t. This refutes an
    unqualified exact-uniqueness step for one letter, without alleging
    an embedding of the full attractor. -/

def shortParent (t x : ℝ) : ℝ := (1 - 2*t/3)*x + t/3
def shortChild (t x : ℝ) : ℝ := t + (3/4)*(1 - 2*t/3)*x

theorem short_collision (t x : ℝ) :
    shortParent t (x/4) = shortChild t x / 3 ∧
    shortParent t (1 - x/4) = 1 - shortChild t x / 3 := by
  unfold shortParent shortChild
  constructor <;> ring

theorem short_distinct {s t : ℝ} (h : s ≠ t) :
    shortParent s 1 - shortParent s 0 ≠ shortParent t 1 - shortParent t 0 := by
  unfold shortParent
  intro he
  apply h
  linarith

end Delayed.Collision

#print axioms Delayed.Collision.block_multiplicity
#print axioms Delayed.Collision.short_collision
#print axioms Delayed.Collision.short_distinct
