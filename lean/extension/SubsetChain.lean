import Chains

noncomputable section
namespace Delayed

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sign the vectors successively, keeping the larger of the two squared norms. -/
lemma far_subsets (s : Finset ℕ) (v : ℕ → E) :
    ∃ a ⊆ s, ∃ b ⊆ s, ∑ i ∈ s, ‖v i‖^2 ≤ ‖(∑ i ∈ a, v i) - ∑ i ∈ b, v i‖^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,∅,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,b,hb,h⟩ := ih
    let u := (∑ j ∈ a, v j) - ∑ j ∈ b, v j
    have hp := parallelogram_law_with_norm ℝ u (v i)
    rw [Finset.sum_insert hi]
    by_cases hl : ‖u - v i‖^2 ≤ ‖u + v i‖^2
    · refine ⟨insert i a,Finset.insert_subset_insert i ha,b,
        hb.trans (Finset.subset_insert _ _),?_⟩
      rw [Finset.sum_insert (show i ∉ a from fun h => hi (ha h)),add_comm (v i),add_sub_right_comm]
      change _ ≤ ‖u + v i‖^2
      change _ ≤ ‖u‖^2 at h
      linarith
    · refine ⟨a,ha.trans (Finset.subset_insert _ _),insert i b,Finset.insert_subset_insert i hb,?_⟩
      rw [Finset.sum_insert (show i ∉ b from fun h => hi (hb h)),add_comm (v i),← sub_sub]
      change _ ≤ ‖u - v i‖^2
      change _ ≤ ‖u‖^2 at h
      linarith

omit [InnerProductSpace ℝ E] in
lemma dist_via (x y u v : E) {e d : ℝ} (hx : dist x u ≤ e) (hy : dist y v ≤ e)
    (h : dist u v ≤ d) : dist x y ≤ d + 2*e := by
  rw [dist_comm y v] at hy
  linarith [dist_triangle x u v, dist_triangle x v y]

/-- Uniform exclusion of approximate subset sums, at every positive scale. -/
theorem System.no_cube [Finite J] (T : System J E) (ssc : T.SSC)
    {l R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    ∃ M : ℕ, 0 < M ∧ ∀ (s : Finset ℕ), M ≤ s.card →
      ∀ t : ℝ, 0 < t → ∀ v : ℕ → E, (∀ i ∈ s, l*t ≤ ‖v i‖ ∧ ‖v i‖ ≤ R*t) →
      ∀ z : E, (∀ a ⊆ s, ∃ y ∈ T.K, ‖y - (z + ∑ i ∈ a, v i)‖ ≤ l*t) → False := by
  classical
  obtain ⟨C,hC,bound⟩ := T.chain_bound ssc
  let B := C * (R + 2*l) + 2*l
  obtain ⟨M,hM⟩ := exists_nat_gt ((2*B)^2 / l^2)
  have hpos : 0 < M := by
    exact_mod_cast (show (0 : ℝ) < M from lt_of_le_of_lt (by positivity) hM)
  refine ⟨M,hpos,?_⟩
  intro s hs t ht v hv z hit
  let p := fun a : Finset ℕ => z + ∑ i ∈ a, v i
  have per (a : Finset ℕ) : ∃ y ∈ T.K, a ⊆ s → dist y (p a) ≤ l*t := by
    by_cases ha : a ⊆ s
    · obtain ⟨y,hy,h⟩ := hit a ha
      exact ⟨y,hy,fun _ => by rw [dist_eq_norm]; exact h⟩
    · obtain ⟨y,hy⟩ := T.inhabited
      exact ⟨y,hy,fun h => (ha h).elim⟩
  choose y hy close using per
  let ε := R*t + 2*(l*t)
  have path (a : Finset ℕ) (ha : a ⊆ s) : Reach T.K ε (y ∅) (y a) := by
    induction a using Finset.induction_on with
    | empty => exact fun _ h _ => h
    | @insert i a hi ih =>
      obtain ⟨his,has⟩ := Finset.insert_subset_iff.mp ha
      intro D hD step
      apply step _ (hy a) (ih has D hD step) _ (hy _)
      refine dist_via _ _ _ _ (close _ has) (close _ ha) ?_
      unfold p
      rw [Finset.sum_insert hi,dist_add_left,dist_comm,dist_eq_norm,add_sub_cancel_right]
      exact (hv i his).2
  have rad (a : Finset ℕ) (ha : a ⊆ s) : ‖∑ i ∈ a, v i‖ ≤ B*t := by
    have near := bound ε (by unfold ε; positivity) _ (hy _) _ (hy _) (path a ha)
    have h := dist_via _ _ _ _ (le_trans (dist_comm _ _).le (close _ (Finset.empty_subset s)))
      (le_trans (dist_comm _ _).le (close _ ha)) near
    simp only [p,Finset.sum_empty,dist_add_left,dist_zero_left] at h
    unfold ε at h
    unfold B
    linarith
  obtain ⟨a,ha,b,hb,hfar⟩ := far_subsets s v
  have upper := (norm_sub_le _ _).trans (add_le_add (rad a ha) (rad b hb))
  have lower : (s.card : ℝ)*(l*t)^2 ≤ ∑ i ∈ s, ‖v i‖^2 := by
    simpa using Finset.sum_le_sum (s := s) (fun i hi =>
      pow_le_pow_left₀ (mul_pos hl ht).le (hv i hi).1 2)
  have big := (div_lt_iff₀ (by positivity : 0 < l^2)).mp (hM.trans_le (Nat.cast_le.mpr hs))
  have hu := (lower.trans hfar).trans (pow_le_pow_left₀ (norm_nonneg _) upper 2)
  linarith only [hu,mul_lt_mul_of_pos_right big (pow_pos ht 2)]

end Delayed
#print axioms Delayed.System.chain_bound
#print axioms Delayed.System.no_cube
