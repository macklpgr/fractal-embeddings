import PrefixTree

noncomputable section
namespace Delayed.System

variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : System I X} {T : System J E} {A B α : ℝ}

/-- The neighbourhood and diameter threshold at one block length.
Every address starts at an arbitrary normalized state. -/
structure Tree.Estimate (F : S.Tree T A B) (x : X) (κ : ℝ) (n : ℕ)
    (C : ℕ) (U : Set ℝ) (δ : ℝ) : Prop where
  rare : ∀ p ξ N, ∀ s ⊆ Finset.range N,
    (∀ i ∈ s, ‖(F.path p ξ i).val.1‖ ∈ U) → 4*s.card ≤ N + C
  cap : ∀ p : S.State T A B, ‖p.val.1‖ ∉ U → ∀ s : Finset (Fin n → I),
    (∀ u ∈ s, ∀ v ∈ s, T.ratio (F.suffix p (List.ofFn u)) =
        T.ratio (F.suffix p (List.ofFn v))) →
    (∀ u ∈ s, ∀ v ∈ s, dist (value (F.desc p (List.ofFn u)).val x)
        (value (F.desc p (List.ofFn v)).val x) ≤ δ) →
    (s.card : ℝ) ≤ (2:ℝ)^((1-κ)*n)

lemma Tree.child (F : S.Tree T A B) (p : S.State T A B) (x : X) (n : ℕ) (u : Fin n → I) :
    T.inverse (F.suffix p (List.ofFn u)) (value p.val (S.points x n u)) =
      value (F.desc p (List.ofFn u)).val x := by
  rw [points,← (F.segment p _).maps,T.inverse_word]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [Fintype I] [Finite J]

theorem Tree.uniform (F : S.Tree T A B)
    (span : S.Spans) (binary : Fintype.card I = 2) (ha : ∀ i, S.a i = α)
    (hA : 0 < A) (hab : A ≤ B) (bad : ¬ T.Resonates α) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S.K,
      ∃ C U δ, IsOpen U ∧ 0 < δ ∧ F.Estimate x κ n C U δ := by
  obtain ⟨x,hx⟩ := S.inhabited
  obtain ⟨i,_⟩ := S.cover x hx
  have hp : 0 < α := (S.pos i).trans_eq (ha i)
  have ht : α < 1 := (ha i).symm.trans_lt (S.lt i)
  obtain ⟨κ,hκ,hk,N,hm⟩ := S.multiplicity T span binary
  refine ⟨κ,hκ,hk,N,?_⟩
  intro n hn x hx
  let μ := A*α^n/B
  have hb := hA.trans_le hab
  have hμ : 0 < μ := by unfold μ; positivity
  have h1 : μ ≤ 1 := (div_le_one hb).mpr
    ((mul_le_of_le_one_right hA.le (pow_le_one₀ hp.le ht.le)).trans hab)
  obtain ⟨L,hL⟩ := hm n hn x hx μ hμ h1
  obtain ⟨U,ho,hU,visits⟩ := T.rare hp ht hA hab bad L
  obtain ⟨δ,hd,cap⟩ := hL U ho hU
  refine ⟨4*L.card,U,δ,ho,hd,fun p ξ => visits _ (F.scores ha p ξ),?_⟩
  intro p he s hr hdist
  apply cap _ p.property.1 he s (fun u => F.suffix p (List.ofFn u)) _ hr
  · intro u hu v hv
    rw [F.child,F.child]
    exact hdist u hu v hv
  · intro u
    have h := (F.window_ratio hA p (List.ofFn u)).1
    rwa [uniform_ratio ha,List.length_ofFn] at h

variable (S T)

/-- Lemma 4 starting from an affine embedding. The score interval, prefix tree,
exceptional sets, visit losses, and positive thresholds are all outputs. -/
theorem lemma_four (span : S.Spans) (binary : Fintype.card I = 2) (ha : ∀ i, S.a i = α)
    (ssc : T.SSC) (p : Parent X E) (into : Set.MapsTo (value p) S.K T.K)
    (nonzero : p.1 ≠ 0) (bad : ¬ T.Resonates α) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ S.Good T A B p ∧ ∃ F : S.Tree T A B,
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S.K,
        ∃ C U δ, IsOpen U ∧ 0 < δ ∧ F.Estimate x κ n C U δ := by
  obtain ⟨A,B,hA,hab,hp,h⟩ := S.normalize T ssc p into nonzero
  exact ⟨A,B,hA,hab,hp,h.tree,h.tree.uniform span binary ha hA hab bad⟩

end Delayed.System
#print axioms Delayed.System.lemma_four
