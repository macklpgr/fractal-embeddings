import BinaryReduction
import Hull
import Realization
import UniformCollisions

/-! Reduction of the full affine embedding problem to the outstanding
bin-selection and synchronization argument. -/
noncomputable section
namespace Delayed.System

variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : System I X} {T : System J E} {A B : ℝ}

/-- The uniform output of Lemma 4. -/
def Tree.CollisionBounds (F : S.Tree T A B) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S.K,
    ∃ C U δ, IsOpen U ∧ 0 < δ ∧ F.Estimate x κ n C U δ

/-- The synchronized substitutions of Lemma 6, with the original words
and untouched gaps recorded alongside the selected alternatives. -/
def Tree.Synchronizes (F : S.Tree T A B) (α : ℝ) : Prop :=
  ∀ M h g : ℕ, 0 < M → 0 < h → 0 < g → ∀ η : ℝ, 0 < η →
    ∃ W : Tree.Schedule F, W.s.card = M ∧ W.Available α h g η

variable (S T) [Finite I] [Finite J] [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

/-- Unconditional reduction, with arbitrary source ratios, lower-dimensional
attractors and singular affine maps. The same tree satisfies all estimates
but cannot supply the schedules. -/
theorem reduction (ssc : T.SSC) (p : Parent X E)
    (into : Set.MapsTo (value p) S.K T.K) {x y : X} (hx : x ∈ S.K) (hy : y ∈ S.K)
    (hne : value p x ≠ value p y) (i : I) (bad : ¬ T.Resonates (S.a i)) :
    ∃ (V : Submodule ℝ X) (U : System Bool V) (α A B : ℝ),
      U.Spans ∧ (∀ j, U.a j = α) ∧ 0 < A ∧ A ≤ B ∧
      Nonempty (U.State T A B) ∧ ∃ F : U.Tree T A B,
        F.CollisionBounds ∧ ¬ F.Synchronizes α := by
  have hc : Continuous (value p) := p.1.continuous.add continuous_const
  obtain ⟨R,_,hm,he,hn,sep⟩ := S.binary_counterexample T hc into hx hy hne i bad
  obtain ⟨o,ho⟩ := R.inhabited
  let z : R.K := ⟨o,ho⟩
  let U := R.onHull z
  let q := R.onHullMap z p
  have hq : Set.MapsTo (value q) U.K T.K := by
    intro x hx
    rw [show value q x = _ from R.onHull_value z p x]
    exact hm hx
  have hnz : q.1 ≠ 0 := R.onHull_nonzero z p (R.stable false _ ho) (R.stable true _ ho)
    (sep o ho o ho)
  have uniform : ∀ j, U.a j = R.a false := by
    intro j
    cases j
    · rfl
    · exact he.symm
  have span : U.Spans := R.onHull_spans z
  obtain ⟨A,B,hA,hab,good,F,cap⟩ := U.lemma_four T span (by simp) uniform ssc q hq hnz hn
  refine ⟨R.dir,U,R.a false,A,B,span,uniform,hA,hab,⟨q,good⟩,F,cap,?_⟩
  intro sync
  obtain ⟨M,h,g,hM,hh,hg,η,hη,no⟩ := F.obstruction span uniform hA hab ssc
  obtain ⟨W,hw,avail⟩ := sync M h g hM hh hg η hη
  exact no W hw avail

/-- Conditional Theorem 1. The extra premise is the block selection problem
of Lemmas 5–6 for trees satisfying Lemma 4. It has no arithmetic hypothesis
or conclusion. -/
theorem rigidity_of_synchronization
    (select : ∀ (V : Submodule ℝ X) (U : System Bool V) (α A B : ℝ),
      U.Spans → (∀ j, U.a j = α) → 0 < A → A ≤ B → Nonempty (U.State T A B) →
      ∀ F : U.Tree T A B, F.CollisionBounds → F.Synchronizes α)
    (ssc : T.SSC) (p : Parent X E)
    (into : Set.MapsTo (value p) S.K T.K) {x y : X} (hx : x ∈ S.K) (hy : y ∈ S.K)
    (hne : value p x ≠ value p y) (i : I) :
    ∃ m : ℕ, 0 < m ∧ ∃ w : List J, w ≠ [] ∧ S.a i ^ m = T.ratio w := by
  by_contra hn
  obtain ⟨V,U,α,A,B,span,uni,hA,hab,ne,F,cap,no⟩ := S.reduction T ssc p into hx hy hne i hn
  exact no (select V U α A B span uni hA hab ne F cap)

end Delayed.System

#print axioms Delayed.System.reduction
#print axioms Delayed.System.rigidity_of_synchronization
