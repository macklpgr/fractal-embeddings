import PrefixTree
import ScaleChoice

noncomputable section
namespace Delayed.System

variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : System I X) (T : System J E)

/-- Any point in the target near enough to one cylinder belongs to it. -/
lemma close_word {Δ : ℝ} (hΔ : 0 < Δ) (gap : T.Gap Δ) (w : List J)
    {x y : E} (hx : x ∈ T.K) (hy : y ∈ T.K) (hd : dist (T.word w x) y < Δ*T.ratio w) :
    ∃ z ∈ T.K, T.word w z = y := by
  induction w generalizing y with
  | nil => exact ⟨y,hy,rfl⟩
  | cons i w ih =>
    have hsmall := hd.trans_le (mul_le_of_le_one_right hΔ.le (T.ratio_le _))
    obtain ⟨z,hz,rfl,_⟩ := T.near_child gap hsmall i (T.inside w hx) hy le_rfl
    rw [word,Function.comp_apply,dist_f,ratio_cons,mul_left_comm Δ] at hd
    obtain ⟨v,hv,he⟩ := ih hz (lt_of_mul_lt_mul_left hd (T.pos i).le)
    exact ⟨v,hv,by rw [word,Function.comp_apply,he]⟩

lemma separated_word {Δ : ℝ} (hΔ : 0 < Δ) (gap : T.Gap Δ) (w : List J)
    (y z : E) (hy : y ∈ T.K) (hz : T.inverse w z ∈ T.K) (hn : T.inverse w y ∉ T.K) :
    Δ * T.ratio w ≤ ‖y-z‖ := by
  by_contra! hd
  rw [← dist_eq_norm,dist_comm,← T.word_inverse w z] at hd
  obtain ⟨x,hx,rfl⟩ := T.close_word hΔ gap w hz hy hd
  exact hn (by rwa [T.inverse_word])

def restrictWord (w : List I) (x : S.K) : S.K := ⟨_,S.inside w x.property⟩

lemma affine_control [FiniteDimensional ℝ X] (span : S.Spans)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Parent X E, ∀ m : ℝ,
      (∀ x : S.K, ‖value p x‖ ≤ m) →
      ∀ x y : S.K, ‖value p x - value p y‖ ≤ m*C*dist x y := by
  obtain ⟨c,hc,h⟩ := S.norming span E
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro p m hm x y
  obtain ⟨z,hz,hp⟩ := h p
  have hu : ‖p‖ ≤ m*c⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hc,mul_comm]
    exact hp.trans (hm ⟨z,hz⟩)
  have hl : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  unfold value
  rw [add_sub_add_right_eq_sub,← map_sub]
  exact (p.1.le_opNorm _).trans (by
    rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hl.trans hu) dist_nonneg)

end Delayed.System
#print axioms Delayed.System.separated_word
