import Similarities
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A bounded-degree test for the whole family of cylinders, in affine-hull coordinates. -/
noncomputable section
open Filter Topology Metric
namespace Delayed

set_option synthInstance.maxSize 4096

private lemma apply_add {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f g : A →L[ℝ] B) (x : A) :
    (f+g) x = f x + g x := rfl

private lemma apply_smul {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (r : ℝ) (f : A →L[ℝ] B) (x : A) :
    (r • f) x = r • f x := rfl

abbrev Quad (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  (X →L[ℝ] X →L[ℝ] ℝ) × (X →L[ℝ] ℝ) × ℝ

variable {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def evalQ (p : Quad X) (x : X) : ℝ := p.1 x x + p.2.1 x + p.2.2

def SymmetricQ (p : Quad X) := ∀ x y, p.1 x y = p.1 y x

lemma continuous_quad : Continuous (fun z : Quad X × X => evalQ z.1 z.2) :=
  (((continuous_fst.fst.clm_apply continuous_snd).clm_apply continuous_snd).add
    (continuous_fst.snd.fst.clm_apply continuous_snd)).add continuous_fst.snd.snd

lemma quad_step {p : Quad X} (hs : SymmetricQ p) {x v : X} {r : ℝ}
    (hr : 0 < r) (h : evalQ p (x + r • v) = evalQ p x) :
    (p.1 x + p.1 x + p.2.1) v = -(r * p.1 v v) := by
  simp only [evalQ, map_add, map_smul, apply_add,
    apply_smul, smul_eq_mul, hs v x] at h
  simp only [apply_add]
  apply mul_left_cancel₀ hr.ne'
  linarith

private lemma normalize_mem {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {v : A} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : A) 1 := by
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

namespace System
variable (S : System I X)

/-- No nonzero functional is constant on the attractor. -/
def Spans : Prop :=
  ∀ L : X →L[ℝ] ℝ, (∀ x ∈ S.K, ∀ y ∈ S.K, L x = L y) → L = 0

variable [FiniteDimensional ℝ X] [Finite I]

/-- A vanishing quadric has zero differential at every point of the attractor.
Take limits of rotated functionals instead of choosing a limiting copy of K. -/
lemma differential (span : S.Spans) {p : Quad X} (hs : SymmetricQ p)
    (h : ∀ x ∈ S.K, evalQ p x = 0) {x : X} (hx : x ∈ S.K) :
    p.1 x + p.1 x + p.2.1 = 0 := by
  let L := p.1 x + p.1 x + p.2.1
  choose u z hz hu using S.cylinder hx
  let w := fun n => List.ofFn (u n)
  have ht : Tendsto (fun n => S.ratio (w n)) atTop (𝓝 0) :=
    S.shrinks (by simp [w]; exact tendsto_id)
  let A := fun n => L.comp (S.rot (w n)).toLinearIsometry.toContinuousLinearMap
  have mem : ∀ n, A n ∈ sphere (0 : X →L[ℝ] ℝ) ‖L‖ := by
    intro n
    rw [mem_sphere, dist_zero_right]
    exact L.opNorm_comp_linearIsometryEquiv (S.rot (w n))
  obtain ⟨D,hD,hd⟩ := S.diameter
  have limit : ∀ a ∈ S.K, Tendsto (fun n => A n a - A n (z n)) atTop (𝓝 0) := by
    intro a ha
    have small := ht.mul_const (‖p.1‖ * D * D)
    rw [zero_mul] at small
    refine squeeze_zero_norm (fun n => ?_) small
    let v := S.rot (w n) (a - z n)
    have hv : ‖v‖ ≤ D := by
      rw [show v = _ from rfl,LinearIsometryEquiv.norm_map,← dist_eq_norm]
      exact hd _ ha _ (hz n)
    have he : x + S.ratio (w n) • v = S.word (w n) a := by
      change x + S.ratio (w n) • S.rot (w n) (a - z n) = _
      rw [← S.diff,show S.word (w n) (z n) = x from hu n,add_sub_cancel]
    rw [← map_sub]
    change ‖L v‖ ≤ _
    have iden : L v = -(S.ratio (w n) * p.1 v v) :=
      quad_step hs (S.ratio_pos _) (by rw [he,h _ (S.inside _ ha),h _ hx])
    rw [iden,norm_neg,norm_mul,Real.norm_of_nonneg (S.ratio_pos _).le]
    exact mul_le_mul_of_nonneg_left ((p.1.le_opNorm₂ v v).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hv (norm_nonneg p.1)) hv
        (norm_nonneg _) (mul_nonneg (norm_nonneg p.1) hD.le))) (S.ratio_pos _).le
  obtain ⟨B,hB,φ,hφ,hlim⟩ := (isCompact_sphere _ _).tendsto_subseq mem
  have zero : B = 0 := by
    apply span
    intro a ha b hb
    have ht' := ((limit a ha).sub (limit b hb)).comp hφ.tendsto_atTop
    simp only [Function.comp_def,sub_sub_sub_cancel_right,sub_self] at ht'
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((hlim.eval_const a).sub (hlim.eval_const b)) ht')
  rw [mem_sphere,dist_zero_right,zero,norm_zero] at hB
  exact norm_eq_zero.mp hB.symm

theorem quad_unique (span : S.Spans) {p : Quad X} (hs : SymmetricQ p)
    (h : ∀ x ∈ S.K, evalQ p x = 0) : p = 0 := by
  have der (x : X) (hx : x ∈ S.K) (y : X) :
      p.1 x y + p.1 x y + p.2.1 y = 0 :=
    DFunLike.congr_fun (S.differential span hs h hx) y
  obtain ⟨a,ha⟩ := S.inhabited
  have hb : p.1 = 0 := by
    ext x y
    have he : p.1 y = 0 := by
      apply span
      intro u hu v hv
      rw [hs y u, hs y v]
      linarith [der u hu y,der v hv y]
    rw [hs,he]
    rfl
  have hl := S.differential span hs h ha
  simp [hb] at hl
  have hc := h _ ha
  simp [evalQ,hb,hl] at hc
  exact Prod.ext hb (Prod.ext hl hc)

/-- Uniform depth, simultaneous in the entire quadric, including its constant term. -/
theorem quad_avoidance (span : S.Spans) :
    ∃ q : ℕ, 0 < q ∧ ∀ p : Quad X, SymmetricQ p → p ≠ 0 →
      ∃ u : Fin q → I, ∀ x ∈ S.K, evalQ p (S.word (List.ofFn u) x) ≠ 0 := by
  by_contra! bad
  have seq (n : ℕ) : ∃ p : Quad X, p ∈ sphere (0 : Quad X) 1 ∧ SymmetricQ p ∧
      ∀ u : Fin (n+1) → I, ∃ x ∈ S.K, evalQ p (S.word (List.ofFn u) x) = 0 := by
    obtain ⟨p,hs,hp,h⟩ := bad (n+1) (Nat.succ_pos n)
    refine ⟨‖p‖⁻¹ • p,?_,?_,?_⟩
    · exact normalize_mem (v := p) hp
    · intro x y
      exact congrArg (fun t : ℝ => ‖p‖⁻¹ • t) (hs x y)
    · intro u
      obtain ⟨x,hx,he⟩ := h u
      refine ⟨x,hx,?_⟩
      simp only [evalQ,Prod.smul_fst,Prod.smul_snd,apply_smul,
        ← smul_add]
      exact (congrArg (‖p‖⁻¹ • ·) he).trans (smul_zero _)
  choose p hp hs hit using seq
  let : ProperSpace (Quad X) := FiniteDimensional.proper ℝ (Quad X)
  obtain ⟨P,hP,φ,hφ,hlim⟩ := (isCompact_sphere (0 : Quad X) 1).tendsto_subseq hp
  have sym : SymmetricQ P := by
    intro x y
    have hc := (continuous_fst.tendsto P).comp hlim
    exact tendsto_nhds_unique ((((hc.eval_const x).eval_const y)).congr'
      (Eventually.of_forall fun n => hs (φ n) x y)) ((hc.eval_const y).eval_const x)
  have hz : P = 0 := by
    apply S.quad_unique span sym
    intro x hx
    choose u z hZ hu using fun n : ℕ => S.cylinder hx (n+1)
    choose a ha he using fun n => hit n (u n)
    let w := fun n => List.ofFn (u n)
    have ht : Tendsto (fun n => S.ratio (w n)) atTop (𝓝 0) :=
      S.shrinks (by simp [w]; exact tendsto_add_atTop_nat 1)
    have hconst : Tendsto (fun n => S.word (w n) (z n)) atTop (𝓝 x) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hu n).symm)
    have hx' := (S.same_limit ht ha hZ hconst).comp hφ.tendsto_atTop
    have hval := (continuous_quad.tendsto (P,x)).comp (hlim.prodMk_nhds hx')
    exact tendsto_nhds_unique (hval.congr' (Eventually.of_forall fun n => he (φ n)))
      tendsto_const_nhds
  simp [hz] at hP

end System
end Delayed

#print axioms Delayed.System.quad_avoidance
