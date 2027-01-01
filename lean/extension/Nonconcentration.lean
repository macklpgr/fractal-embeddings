import WordGeometry

noncomputable section
namespace Delayed.System
variable {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [Finite I] (S : System I X)

/-- The nonconcentration test in Lemma 5 holds throughout an entire tail
cylinder of one fixed length, independent of the affine map. -/
theorem tail_cylinder (span : S.Spans) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ d : ℕ, ∀ p : Parent X E, ∃ u : Fin d → I, ∀ x ∈ S.K, ∀ y ∈ S.K,
      ‖value p y‖ ≤ 2*‖value p (S.word (List.ofFn u) x)‖ := by
  obtain ⟨C,hC,ctrl⟩ := S.affine_control span E
  obtain ⟨D,hD,diam⟩ := S.diameter
  obtain ⟨_,τ,_,ht,hp,bounds⟩ := S.bounds
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (show 0 < (1:ℝ)/(2*C*D) by positivity) ht
  have he := (lt_div_iff₀ (by positivity : 0 < 2*C*D)).mp hd
  refine ⟨d,?_⟩
  intro p
  have cont : Continuous (value p) := p.1.continuous.add continuous_const
  obtain ⟨z,hz,hmax⟩ := S.compact.exists_isMaxOn S.inhabited cont.norm.continuousOn
  obtain ⟨u,t,ht',hu⟩ := S.cylinder hz d
  refine ⟨u,?_⟩
  intro x hx y hy
  let w := List.ofFn u
  have hdist : dist z (S.word w x) ≤ τ^d * D := by
    rw [← hu,show List.ofFn u = w from rfl,dist_word]
    have hr := S.ratio_bound w fun i => (bounds i).2
    rw [show w.length = d by simp [w]] at hr
    exact mul_le_mul hr (diam _ ht' _ hx) dist_nonneg (pow_pos hp _).le
  have hc : ‖value p z - value p (S.word w x)‖ ≤
      ‖value p z‖ * C * dist z (S.word w x) :=
    ctrl p _ (fun x => hmax x.property) ⟨z,hz⟩ ⟨_,S.inside w hx⟩
  have hb := hc.trans (mul_le_mul_of_nonneg_left hdist
    (mul_nonneg (norm_nonneg _) hC.le))
  change ‖value p y‖ ≤ 2*‖value p (S.word w x)‖
  have hzy : ‖value p y‖ ≤ ‖value p z‖ := hmax hy
  linarith only [hzy,hb,mul_le_mul_of_nonneg_left he.le (norm_nonneg (value p z)),
    norm_sub_norm_le (value p z) (value p (S.word w x))]

end Delayed.System
#print axioms Delayed.System.tail_cylinder
