import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Module.Basic

/-!
Section 5 of "Affine embeddings of self-similar sets by delayed
substitutions", in final-scale coordinates. The source X is the attractor
as a metric space. The target E is a real normed vector space. Indices
are segment numbers, so selected blocks and ordinary gaps both count.
The displacement at segment i has already been divided by the product
of the target contractions *after* that segment.
-/

noncomputable section
namespace Delayed

variable {X E : Type} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inverse target similarity. It is important that the ratio does not
    change with the edit bit, even though the rotation and translation do. -/
def pull (b : ℝ) (V : E ≃ₗᵢ[ℝ] E) (t y : E) : E :=
  b⁻¹ • V.symm (y - t)

lemma pull_change (b r : ℝ) (hb : 0 < b) (V : E ≃ₗᵢ[ℝ] E) (t y z : E) :
    pull b V t (y + (b * r) • z) = pull b V t y + r • V.symm z := by
  unfold pull
  rw [add_sub_right_comm, map_add, map_smul, smul_add, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]

/-- A forward operator bound controls the inverse operator with no
    dimension factor, including for orientation-reversing isometries. -/
lemma inverse_change (U V : E ≃ₗᵢ[ℝ] E) (δ : ℝ)
    (close : ∀ x, ‖U x - V x‖ ≤ δ * ‖x‖) (x : E) :
    ‖U.symm x - V.symm x‖ ≤ δ * ‖x‖ := by
  have h := close (U.symm x)
  rw [U.apply_symm_apply, U.symm.norm_map] at h
  rw [← V.norm_map (U.symm x - V.symm x), map_sub, V.apply_symm_apply, norm_sub_rev]
  exact h

/-- All geometric inputs are local in the segment index. In a gap set
    the two options equal and both mass and turn to zero. For a selected
    block, base i is the original tail point at the end of that block. -/
structure Plan (X E : Type) [PseudoMetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  n : ℕ
  Y : Set E
  sep : ℝ
  sep_pos : 0 < sep
  F : ℕ → X → E
  source : ℕ → Bool → X → X
  V : ℕ → Bool → E ≃ₗᵢ[ℝ] E
  t : ℕ → Bool → E
  b : ℕ → ℝ
  r : ℕ → ℝ
  d : ℕ → X → E
  base : ℕ → X
  mass : ℕ → ℝ
  turn : ℕ → ℝ
  lip : ℝ
  gap : ℝ
  lip_nn : 0 ≤ lip
  gap_nn : 0 ≤ gap
  ratio : ∀ i < n, 0 < b i ∧ b i ≤ 1
  tail : ∀ i < n, r i = b i * r (i + 1)
  terminal : r n = 1
  bound : ∀ i < n, ∀ x, ‖d i x‖ ≤ mass i
  regular : ∀ i < n, ∀ x y, ‖d i x - d i y‖ ≤ mass i * lip * dist x y
  turn_nn : ∀ i < n, 0 ≤ turn i
  rotation : ∀ i < n, ∀ a x, ‖V i a x - V i false x‖ ≤ turn i * ‖x‖
  -- After an edited block even the terminal segment must include the gap.
  nextGap : ∀ i < n, mass i ≠ 0 →
    i + 1 < n ∧ ∀ a x, dist (source (i + 1) a x) (base i) ≤ gap
  initial : ∀ x, F 0 x ∈ Y
  reference : ∀ i < n, ∀ a x, pull (b i) (V i a) (t i a) (F i (source i a x)) ∈ Y
  update : ∀ i < n, ∀ a x, pull (b i) (V i a) (t i a) (F i (source i a x))
      = F (i + 1) x + r (i + 1) • (if a then d i x else 0)
  -- If y lies in Y but outside the selected piece, it is separated
  -- from every z whose inverse image is in Y.
  separated : ∀ i < n, ∀ a y z, y ∈ Y →
    pull (b i) (V i a) (t i a) z ∈ Y → pull (b i) (V i a) (t i a) y ∉ Y →
    sep * b i ≤ ‖y - z‖

namespace Plan

variable (P : Plan X E)

def budget (k : ℕ) := ∑ i ∈ Finset.range k, P.mass i
def angle (k : ℕ) := ∑ i ∈ Finset.range k, P.turn i

lemma mass_nn {i : ℕ} (hi : i < P.n) : 0 ≤ P.mass i :=
  (norm_nonneg _).trans (P.bound i hi (P.base i))

lemma angle_nn {k : ℕ} (hk : k ≤ P.n) : 0 ≤ P.angle k :=
  Finset.sum_nonneg fun i hi => P.turn_nn i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)

lemma budget_le {k : ℕ} (hk : k ≤ P.n) : P.budget k ≤ P.budget P.n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun _ hi _ => P.mass_nn (Finset.mem_range.mp hi)

lemma tail_bound {k : ℕ} (hk : k ≤ P.n) : 0 < P.r k ∧ P.r k ≤ 1 := by
  induction hk using Nat.decreasingInduction with
  | self => rw [P.terminal]; exact ⟨zero_lt_one, le_rfl⟩
  | of_succ k hk ih =>
    rw [P.tail k hk]
    exact ⟨mul_pos (P.ratio k hk).1 ih.1,
      (mul_le_of_le_one_right (P.ratio k hk).1.le ih.2).trans (P.ratio k hk).2⟩

variable (edit : ℕ → Bool)

/-- The genuine normalized maps obtained by doing all requested edits. -/
def actual : ℕ → X → E
  | 0 => P.F 0
  | i + 1 => fun x => pull (P.b i) (P.V i (edit i)) (P.t i (edit i))
        (actual i (P.source i (edit i) x))

/-- Incoming error in final-scale units. The inverse rotation acts last. -/
def err : ℕ → X → E
  | 0 => fun _ => 0
  | i + 1 => fun x =>
    (P.V i (edit i)).symm (err i (P.source i (edit i) x)) +
    (if edit i then P.d i x else 0)

theorem exact_error {k : ℕ} (hk : k ≤ P.n) (x : X) :
    P.actual edit k x = P.F k x + P.r k • P.err edit k x := by
  induction k generalizing x with
  | zero => simp [actual, err]
  | succ i ih =>
    simp only [actual, err]
    rw [ih (Nat.le_of_lt hk), P.tail i hk, pull_change _ _ (P.ratio i hk).1,
      P.update i hk, smul_add, add_assoc, add_comm (_ • _) (_ • _)]

theorem bounded_error {k : ℕ} (hk : k ≤ P.n) (x : X) :
    ‖P.err edit k x‖ ≤ P.budget k := by
  induction k generalizing x with
  | zero => simp [err, budget]
  | succ i ih =>
    rw [err, budget, Finset.sum_range_succ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [LinearIsometryEquiv.norm_map]
      exact ih (Nat.le_of_lt hk) _
    · split
      · exact P.bound i hk x
      · rw [norm_zero]; exact P.mass_nn hk

/-- Every edited prefix stays in Y. The comparison is with the selected
    piece for the *original* prefix, never with a newly stopped word. -/
theorem stays (small : P.budget P.n < P.sep) {k : ℕ} (hk : k ≤ P.n) (x : X) :
    P.actual edit k x ∈ P.Y := by
  induction k generalizing x with
  | zero => exact P.initial x
  | succ i ih =>
    let u := P.source i (edit i) x
    have hi : i < P.n := hk
    have hb := (P.ratio i hi).1
    have ht := P.tail_bound hk
    have hr := (P.tail_bound hi.le).1
    have hle : P.r i ≤ P.b i := by
      rw [P.tail i hi]; exact mul_le_of_le_one_right hb.le ht.2
    rw [actual]
    by_contra outside
    have lo := P.separated i hi (edit i) _ _ (ih hi.le u) (P.reference i hi (edit i) x) outside
    change P.sep * P.b i ≤ ‖P.actual edit i u - P.F i u‖ at lo
    rw [P.exact_error edit hi.le, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le] at lo
    have up : P.r i * ‖P.err edit i u‖ < P.sep * P.b i := by
      calc
        _ < P.r i * P.sep := mul_lt_mul_of_pos_left
          (((P.bounded_error edit hi.le u).trans (P.budget_le hi.le)).trans_lt small) hr
        _ ≤ P.b i * P.sep := mul_le_mul_of_nonneg_right hle P.sep_pos.le
        _ = _ := mul_comm _ _
    exact up.not_ge lo

/-- The vector from segment j after the *reference* inverse rotations
    up to boundary k. In particular the segment j rotation is excluded.
    The recursion never interchanges two factors. -/
def vector (j : ℕ) : ℕ → E
  | 0 => P.d j (P.base j)
  | i + 1 => if j < i then (P.V i false).symm (vector j i) else P.d j (P.base j)

lemma vector_norm (j k : ℕ) :
    ‖P.vector j k‖ = ‖P.d j (P.base j)‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [vector]; split
    · rw [LinearIsometryEquiv.norm_map, ih]
    · rfl

def ideal (k : ℕ) := ∑ j ∈ Finset.range k, if edit j then P.vector j k else 0

lemma ideal_step (k : ℕ) :
    P.ideal edit (k + 1) = (P.V k false).symm (P.ideal edit k) +
        (if edit k then P.d k (P.base k) else 0) := by
  unfold ideal
  rw [Finset.sum_range_succ, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [vector, ite_eq_left (Finset.mem_range.mp hj)]
    split
    · rfl
    · exact (map_zero _).symm
  · rw [vector, ite_eq_right (lt_irrefl k)]

/-- The error of a transported incoming vector is controlled using the
    *actual* vector bound, which needs no cancellation or commutation. -/
lemma compare_rotation {i : ℕ} (hi : i < P.n) (v w : E)
    (hv : ‖v‖ ≤ P.budget i) :
    ‖(P.V i (edit i)).symm v - (P.V i false).symm w‖ ≤
      P.turn i * P.budget i + ‖v - w‖ := by
  rw [← sub_add_sub_cancel _ ((P.V i false).symm v) _]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (inverse_change _ _ _ (P.rotation i hi (edit i)) v).trans
      (mul_le_mul_of_nonneg_left hv (P.turn_nn i hi))
  · rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- At boundary k the evaluation point matters only if segment k-1
    can have nonzero displacement. An outgoing gap supplies this condition. -/
def admissible (k : ℕ) (x : X) : Prop :=
  ∀ j, j + 1 = k → P.mass j ≠ 0 → dist x (P.base j) ≤ P.gap

lemma through_gap {i : ℕ} (hi : i < P.n) (a : Bool) (x : X) :
    P.admissible i (P.source i a x) := by
  intro j hj hm
  subst i
  exact (P.nextGap j (Nat.lt_of_succ_lt hi) hm).2 a x

lemma end_admissible (x : X) : P.admissible P.n x := by
  intro j hj hm
  have hj' : j < P.n := by omega
  have := (P.nextGap j hj' hm).1
  omega

lemma compare_addition {i : ℕ} (hi : i < P.n) {x : X} (hx : P.admissible (i+1) x) :
    ‖(if edit i then P.d i x else 0) - (if edit i then P.d i (P.base i) else 0)‖ ≤
      P.mass i * P.lip * P.gap := by
  split
  · refine (P.regular i hi x (P.base i)).trans ?_
    by_cases hm : P.mass i = 0
    · simp [hm]
    · exact mul_le_mul_of_nonneg_left (hx i rfl hm) (mul_nonneg (P.mass_nn hi) P.lip_nn)
  · rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (P.mass_nn hi) P.lip_nn) P.gap_nn

/-- Quantitative stability of the whole edited prefix. No assumption
    on how many edit options are taken, or on their mutual directions. -/
theorem compared {k : ℕ} (hk : k ≤ P.n) (x : X) (hx : P.admissible k x) :
    ‖P.err edit k x - P.ideal edit k‖ ≤
       P.budget k * (P.angle k + P.lip * P.gap) := by
  induction k generalizing x with
  | zero => simp [err, ideal, budget]
  | succ i ih =>
    have hi : i < P.n := hk
    let y := P.source i (edit i) x
    have hrec := ih hi.le y (P.through_gap hi (edit i) x)
    have hrot := P.compare_rotation edit hi _ (P.ideal edit i) (P.bounded_error edit hi.le y)
    have hterm := P.compare_addition edit hi hx
    simp only [err, P.ideal_step edit i, add_sub_add_comm]
    apply (norm_add_le _ _).trans
    have hb : P.budget (i+1) = P.budget i + P.mass i := Finset.sum_range_succ _ _
    have ha : P.angle (i+1) = P.angle i + P.turn i := Finset.sum_range_succ _ _
    rw [hb, ha]
    refine (add_le_add hrot hterm).trans ?_
    linarith only [hrec, mul_nonneg (P.mass_nn hi)
      (add_nonneg (P.angle_nn hi.le) (P.turn_nn i hi))]

/-- Section 5, simultaneous substitutions. All vectors in the sum are
    independent of the chosen edit mask. The point in Y is obtained by
    the genuine composed maps. -/
theorem all_subsets (small : P.budget P.n < P.sep) (x : X) :
    P.actual edit P.n x ∈ P.Y ∧
    ‖P.actual edit P.n x - (P.F P.n x +
        ∑ j ∈ Finset.range P.n, if edit j then P.vector j P.n else 0)‖ ≤
        P.budget P.n * (P.angle P.n + P.lip * P.gap) := by
  refine ⟨P.stays edit small le_rfl x, ?_⟩
  rw [P.exact_error edit le_rfl, P.terminal, one_smul, add_sub_add_left_eq_sub]
  exact P.compared edit le_rfl x (P.end_admissible x)

end Plan
end Delayed

#print axioms Delayed.Plan.all_subsets
