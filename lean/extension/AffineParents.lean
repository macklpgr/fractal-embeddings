import SphereBlocks
import Substitutions
import Mathlib.Data.Set.Finite.List

noncomputable section
open Filter Topology Metric
namespace Delayed

variable {I X J E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Parent (X E : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := (X →L[ℝ] E) × E

def value (p : Parent X E) (x : X) := p.1 x + p.2

lemma value_cont (x : X) : Continuous (fun p : Parent X E => value p x) :=
  (continuous_fst.clm_apply continuous_const).add continuous_snd

namespace System

variable (S : System I X) (T : System J E)

def inverse (w : List J) (y : E) :=
  pull (T.ratio w) (T.rot w) (T.word w 0) y

lemma inverse_cont (w : List J) : Continuous (T.inverse w) :=
  ((T.rot w).symm.continuous.comp (continuous_id.sub continuous_const)).const_smul _

lemma word_inverse (w : List J) (y : E) : T.word w (T.inverse w y) = y := by
  rw [← T.affine]
  change T.ratio w • T.rot w ((T.ratio w)⁻¹ • (T.rot w).symm (y - T.word w 0)) +
    T.word w 0 = y
  rw [map_smul,LinearIsometryEquiv.apply_symm_apply,smul_smul,
    mul_inv_cancel₀ (T.ratio_pos _).ne',one_smul,sub_add_cancel]

lemma inverse_word (w : List J) (x : E) : T.inverse w (T.word w x) = x := by
  unfold inverse pull
  rw [T.diff,sub_zero,map_smul,LinearIsometryEquiv.symm_apply_apply,smul_smul,
    inv_mul_cancel₀ (T.ratio_pos _).ne',one_smul]

lemma finite_suffix [Finite J] {μ : ℝ} (hμ : 0 < μ) :
    {w : List J | μ ≤ T.ratio w}.Finite := by
  obtain ⟨_,τ,_,ht,hp,h⟩ := T.bounds
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hμ ht
  apply (List.finite_length_lt J n).subset
  intro w hw
  by_contra hlen
  have hl : n ≤ w.length := le_of_not_gt hlen
  exact hn.not_ge (le_trans hw ((T.ratio_bound w (fun i => (h i).2)).trans
    (pow_le_pow_of_le_one hp.le ht.le hl)))

variable [FiniteDimensional ℝ X]

lemma zero_parent (span : S.Spans) {p : Parent X E}
    (h : ∀ x ∈ S.K, value p x = 0) : p = 0 := by
  have hl : p.1 = 0 := by
    ext z
    let L : X →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (((innerₗ E) (p.1 z)).comp p.1.toLinearMap)
    have hL : L = 0 := by
      apply span
      intro x hx y hy
      have he : p.1 x = p.1 y := add_right_cancel ((h x hx).trans (h y hy).symm)
      change inner ℝ (p.1 z) (p.1 x) = inner ℝ (p.1 z) (p.1 y)
      rw [he]
    have hz : inner ℝ (p.1 z) (p.1 z) = 0 := DFunLike.congr_fun hL z
    rw [real_inner_self_eq_norm_sq] at hz
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  obtain ⟨x,hx⟩ := S.inhabited
  exact Prod.ext hl (by simpa [value,hl] using h x hx)

variable [FiniteDimensional ℝ E]

/-- Uniform control of both affine coefficients from values on the attractor. -/
lemma norming (span : S.Spans) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ c : ℝ, 0 < c ∧ ∀ p : Parent X E, ∃ x ∈ S.K, c * ‖p‖ ≤ ‖value p x‖ := by
  by_contra! bad
  have sqn (n : ℕ) : ∃ p : Parent X E, p ∈ sphere (0 : Parent X E) 1 ∧
      ∀ x ∈ S.K, ‖value p x‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨p,hp⟩ := bad (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨x,hx⟩ := S.inhabited
    have hn : 0 < ‖p‖ := by
      by_contra! hz
      exact (hp x hx).not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hz).trans
        (norm_nonneg _))
    refine ⟨‖p‖⁻¹ • p,?_,?_⟩
    · rw [mem_sphere,dist_zero_right (‖p‖⁻¹ • p),norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hn.ne']
    · intro y hy
      have he : value (‖p‖⁻¹ • p) y = ‖p‖⁻¹ • value p y := (smul_add _ _ _).symm
      rw [he,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hn,mul_comm]
      exact hp y hy
  choose p hp hv using sqn
  let : ProperSpace (Parent X E) := FiniteDimensional.proper ℝ _
  obtain ⟨P,hP,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hp
  have zero : P = 0 := by
    apply S.zero_parent span
    intro x hx
    have hm := squeeze_zero_norm (fun n => (hv n x hx).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique ((value_cont x).tendsto P |>.comp ht) (hm.comp hφ.tendsto_atTop)
  simp [zero] at hP

/-- A compact ambient ball suffices. No compactness hypothesis on the parent family. -/
lemma parent_ball (span : S.Spans) :
    ∃ K : Set (Parent X E), IsCompact K ∧
      ∀ p : Parent X E, Set.MapsTo (value p) S.K T.K → p ∈ K := by
  obtain ⟨c,hc,h⟩ := S.norming span E
  obtain ⟨D,hD⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp T.compact.isBounded
  let : ProperSpace (Parent X E) := FiniteDimensional.proper ℝ _
  refine ⟨_,isCompact_closedBall (0 : Parent X E) (D/c),?_⟩
  intro p hp
  obtain ⟨x,hx,he⟩ := h p
  have hu := mem_closedBall.mp (hD (hp hx))
  rw [dist_zero_right] at hu
  rw [mem_closedBall,dist_zero_right p,le_div_iff₀ hc,mul_comm]
  exact he.trans hu

end System
end Delayed

#print axioms Delayed.System.parent_ball
