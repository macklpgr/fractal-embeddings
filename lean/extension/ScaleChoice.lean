import SubsetChain

noncomputable section
open Filter Topology
namespace Delayed

variable {J X E : Type} [PseudoMetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

lemma Plan.realize (P : Plan X E) (small : P.budget P.n < P.sep)
    (x : X) {a : Finset ℕ} (ha : a ⊆ Finset.range P.n) :
    ∃ y ∈ P.Y, ‖y - (P.F P.n x + ∑ i ∈ a, P.vector i P.n)‖ ≤
      P.budget P.n * (P.angle P.n + P.lip * P.gap) := by
  have h := P.all_subsets (fun i => decide (i ∈ a)) small x
  have he : (Finset.range P.n).filter (· ∈ a) = a := by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => ha hi)
  refine ⟨_,h.1,?_⟩
  simpa only [decide_eq_true_eq,← Finset.sum_filter,he] using h.2

/-- The local size and gap tests for the chosen segments, in final-scale units.
All other segments are gaps. The displacement and angle are zero there. -/
structure Window (P : Plan X E) (s : Finset ℕ) (l R t η : ℝ) : Prop where
  valid : s ⊆ Finset.range P.n
  lower : ∀ i ∈ s, l * t ≤ ‖P.d i (P.base i)‖
  upper : ∀ i ∈ s, P.mass i ≤ R * t
  angle : ∀ i ∈ s, P.turn i ≤ η
  gaps : ∀ i < P.n, i ∉ s → P.mass i = 0 ∧ P.turn i = 0

lemma Window.totals {P : Plan X E} {s : Finset ℕ} {l R t η : ℝ}
    (h : Window P s l R t η) :
    P.budget P.n ≤ (s.card:ℝ)*R*t ∧ P.angle P.n ≤ (s.card:ℝ)*η := by
  unfold Plan.budget Plan.angle
  rw [← Finset.sum_subset h.valid (fun i hi hn => (h.gaps i (Finset.mem_range.mp hi) hn).1),
      ← Finset.sum_subset h.valid (fun i hi hn => (h.gaps i (Finset.mem_range.mp hi) hn).2)]
  constructor
  · simpa [mul_assoc] using Finset.sum_le_sum h.upper
  · simpa using Finset.sum_le_sum h.angle

lemma scales {α l R Δ C D : ℝ} (ha : 0 < α) (ha' : α < 1) (hl : 0 < l)
    (hR : 0 < R) (hd : 0 < Δ) {M : ℕ} (hm : 0 < M) :
    ∃ h g : ℕ, 0 < h ∧ 0 < g ∧ ∃ η : ℝ, 0 < η ∧
      M*R*α^h < Δ ∧ M*R*(M*η + C*(α^g*D)) < l/10 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha'
  have hh := ht.const_mul ((M:ℝ)*R)
  have hg := ht.const_mul ((M:ℝ)*R*C*D)
  rw [mul_zero] at hh hg
  obtain ⟨h,hp,hs⟩ := ((eventually_gt_atTop 0).and
    (hh.eventually (Iio_mem_nhds hd))).exists
  obtain ⟨g,gp,gs⟩ := ((eventually_gt_atTop 0).and
    (hg.eventually (Iio_mem_nhds (show 0 < l/20 by positivity)))).exists
  let η := (l/20) / (M*R*M)
  have he : η * (M*R*M) = l/20 := div_mul_cancel₀ _ (by positivity)
  refine ⟨h,g,hp,gp,η,by unfold η; positivity,hs,?_⟩
  change M*R*C*D*α^g < l/20 at gs
  linarith only [he,gs]

/-- The negation of arbitrarily large synchronized plans. Only the segment
hypotheses of the released Plan and local numerical tests are needed. -/
theorem System.no_plan [Finite J] (T : System J E) (ssc : T.SSC)
    {α l R Δ C D : ℝ} (ha : 0 < α) (ha' : α < 1) (hl : 0 < l) (hR : 0 < R)
    (hd : 0 < Δ) (hc : 0 ≤ C) :
    ∃ M h g : ℕ, 0 < M ∧ 0 < h ∧ 0 < g ∧ ∃ η : ℝ, 0 < η ∧
      ∀ (P : Plan X E), P.Y = T.K → Δ ≤ P.sep → P.lip ≤ C → P.gap ≤ α^g*D →
      ∀ s : Finset ℕ, s.card = M → Window P s l R (α^h) η → False := by
  obtain ⟨M,hm,no⟩ := T.no_cube ssc hl hR
  obtain ⟨h,g,hp,gp,η,hη,hs,he⟩ := scales (C := C) (D := D) ha ha' hl hR hd hm
  refine ⟨M,h,g,hm,hp,gp,η,hη,?_⟩
  intro P hy hsep hlip hgap s hcard w
  obtain ⟨hb,ht⟩ := w.totals
  rw [hcard] at hb ht
  have small := hb.trans_lt (hs.trans_le hsep)
  have ht' := pow_pos ha h
  refine no s hcard.ge _ ht' (fun i => P.vector i P.n) ?_ (P.F P.n (P.base 0)) ?_
  · intro i hi
    rw [P.vector_norm]
    exact ⟨w.lower _ hi,(P.bound i (Finset.mem_range.mp (w.valid hi)) _).trans (w.upper i hi)⟩
  intro a haS
  obtain ⟨y,hy',hclose⟩ := P.realize small (P.base 0) (haS.trans w.valid)
  refine ⟨y,hy ▸ hy',hclose.trans ?_⟩
  have ha0 := P.angle_nn (k := P.n) le_rfl
  calc
    _ ≤ M*R*α^h * (M*η + C*(α^g*D)) := mul_le_mul hb
      (add_le_add ht (mul_le_mul hlip hgap P.gap_nn hc))
      (add_nonneg ha0 (mul_nonneg P.lip_nn P.gap_nn)) (by positivity)
    _ ≤ l * α^h := by linarith only [mul_lt_mul_of_pos_right he ht',mul_pos hl ht']

end Delayed

#print axioms Delayed.System.no_plan
