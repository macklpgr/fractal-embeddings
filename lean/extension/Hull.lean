import AffineParents
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
namespace Delayed.System
variable {I X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : System I X)

/-- The direction space of the affine hull. -/
def dir := Submodule.span ℝ {z : X | ∃ x ∈ S.K, ∃ y ∈ S.K, x-y=z}

lemma diff_mem {x y : X} (hx : x ∈ S.K) (hy : y ∈ S.K) : x-y ∈ S.dir :=
  Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

lemma rot_mem (i : I) (x : X) (hx : x ∈ S.dir) : S.U i x ∈ S.dir := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hz
    apply (S.dir.smul_mem_iff (S.pos i).ne').mp
    rw [map_sub,smul_sub]
    simpa using S.diff_mem (S.stable i _ ha) (S.stable i _ hb)
  | zero => rw [map_zero]; exact S.dir.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact S.dir.add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact S.dir.smul_mem _ hx

def embed (o : X) (z : S.dir) : X := z.val + o

lemma embed_iso (o : X) : Isometry (S.embed o) := by
  apply Isometry.of_dist_eq
  intro x y
  unfold embed
  rw [dist_add_right]
  rfl

variable [FiniteDimensional ℝ X]

def restrictRot (i : I) : S.dir ≃ₗᵢ[ℝ] S.dir :=
  let f : S.dir →ₗᵢ[ℝ] S.dir :=
    ⟨(S.U i).toLinearEquiv.toLinearMap.restrict (S.rot_mem i),fun x => (S.U i).norm_map x.val⟩
  LinearIsometryEquiv.ofSurjective f (LinearMap.surjective_of_injective
    (f := f.toLinearMap) f.injective)

def shift (i : I) (o : S.K) : S.dir :=
  ⟨S.f i o.val - o.val,S.diff_mem (S.stable i _ o.property) o.property⟩

lemma lift_formula (o : S.K) (i : I) (z : S.dir) :
    S.embed o (S.a i • S.restrictRot i z + S.shift i o) = S.f i (S.embed o z) := by
  change S.a i • S.U i z.val + (S.f i o.val - o.val) + o.val =
    S.a i • S.U i (z.val + o.val) + S.b i
  rw [add_assoc,sub_add_cancel,map_add,smul_add,add_assoc]
  rfl

def onHull (o : S.K) : System I S.dir where
  K := S.embed o ⁻¹' S.K
  compact := (S.embed_iso o).isClosedEmbedding.isCompact_preimage S.compact
  inhabited := ⟨0,show S.embed o 0 ∈ S.K by simp [embed]⟩
  a := S.a
  pos := S.pos
  lt := S.lt
  U := S.restrictRot
  b i := S.shift i o
  stable i x hx := by
    change S.embed o _ ∈ S.K
    rw [S.lift_formula]
    exact S.stable _ _ hx
  cover y hy := by
    obtain ⟨i,x,hx,he⟩ := S.cover (S.embed o y) hy
    let z : S.dir := ⟨x-o.val,S.diff_mem hx o.property⟩
    have hz : S.embed o z = x := sub_add_cancel _ _
    refine ⟨i,z,show S.embed o z ∈ S.K by rwa [hz],(S.embed_iso o).injective ?_⟩
    rw [S.lift_formula,hz]
    exact he

theorem onHull_spans (o : S.K) : (S.onHull o).Spans := by
  intro L h
  ext z
  obtain ⟨z,hz⟩ := z
  change L ⟨z,hz⟩ = 0
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    let u : S.dir := ⟨x-o.val,S.diff_mem hx o.property⟩
    let v : S.dir := ⟨y-o.val,S.diff_mem hy o.property⟩
    have hu : u ∈ (S.onHull o).K := by
      change x-o.val + o.val ∈ S.K
      rwa [sub_add_cancel]
    have hv : v ∈ (S.onHull o).K := by
      change y-o.val + o.val ∈ S.K
      rwa [sub_add_cancel]
    have he : (⟨x-y,S.diff_mem hx hy⟩ : S.dir) = u-v :=
      Subtype.ext (sub_sub_sub_cancel_right _ _ _).symm
    rw [he,map_sub,h _ hu _ hv,sub_self]
  | zero => exact map_zero L
  | add x y hx hy hx' hy' =>
    change L ((⟨x,hx⟩ : S.dir) + ⟨y,hy⟩) = 0
    rw [map_add,hx',hy',add_zero]
  | smul a x hx hx' =>
    change L (a • (⟨x,hx⟩ : S.dir)) = 0
    rw [map_smul,hx',smul_zero]


omit [FiniteDimensional ℝ X]

def onHullMap (o : S.K) (p : Parent X E) : Parent S.dir E :=
  (p.1.domRestrict S.dir,value p o)

lemma onHull_value (o : S.K) (p : Parent X E) (x : S.dir) :
    value (S.onHullMap o p) x = value p (S.embed o x) := by
  change p.1 x.val + (p.1 o.val + p.2) = p.1 (x.val + o.val) + p.2
  rw [map_add,add_assoc]

lemma onHull_nonzero (o : S.K) (p : Parent X E) {x y : X} (hx : x ∈ S.K) (hy : y ∈ S.K)
    (hne : value p x ≠ value p y) : (S.onHullMap o p).1 ≠ 0 := by
  intro h
  have he : p.1 (x-y) = 0 := DFunLike.congr_fun h ⟨x-y,S.diff_mem hx hy⟩
  rw [map_sub] at he
  exact hne (congrArg (· + p.2) (sub_eq_zero.mp he))

end Delayed.System
#print axioms Delayed.System.onHull_spans
