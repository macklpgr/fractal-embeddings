import Collisions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.OfFn

/-! Similarities, in outermost-first word order. -/
noncomputable section
namespace Delayed

structure System (I X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  K : Set X
  compact : IsCompact K
  inhabited : K.Nonempty
  a : I → ℝ
  pos : ∀ i, 0 < a i
  lt : ∀ i, a i < 1
  U : I → X ≃ₗᵢ[ℝ] X
  b : I → X
  stable : ∀ i x, x ∈ K → a i • U i x + b i ∈ K
  cover : ∀ y ∈ K, ∃ i, ∃ x ∈ K, a i • U i x + b i = y

namespace System
variable {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : System I X)

def f (i : I) (x : X) := S.a i • S.U i x + S.b i

def word : List I → X → X
  | [] => id
  | i :: w => S.f i ∘ word w

def ratio (w : List I) : ℝ := (w.map S.a).prod

def rot : List I → X ≃ₗᵢ[ℝ] X
  | [] => LinearIsometryEquiv.refl ℝ X
  | i :: w => (rot w).trans (S.U i)

@[simp] lemma ratio_nil : S.ratio [] = 1 := rfl

@[simp] lemma ratio_cons (i : I) (w : List I) :
    S.ratio (i :: w) = S.a i * S.ratio w := by simp [ratio]

lemma ratio_append (v w : List I) :
    S.ratio (v ++ w) = S.ratio v * S.ratio w := by simp [ratio]

lemma word_append (v w : List I) (x : X) :
    S.word (v ++ w) x = S.word v (S.word w x) := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append, word, Function.comp_apply, ih]

lemma ratio_pos (w : List I) : 0 < S.ratio w := by
  induction w with
  | nil => exact zero_lt_one
  | cons i w ih => rw [ratio_cons]; exact mul_pos (S.pos i) ih

lemma ratio_bound (w : List I) {τ : ℝ} (h : ∀ i, S.a i ≤ τ) :
    S.ratio w ≤ τ ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons, pow_succ', ratio_cons]
    exact mul_le_mul (h i) ih (S.ratio_pos _).le ((S.pos i).le.trans (h i))

lemma ratio_le (w : List I) : S.ratio w ≤ 1 := by
  simpa using S.ratio_bound w (τ := 1) (fun i => (S.lt i).le)

lemma bounds [Finite I] : ∃ ρ τ : ℝ, 0 < ρ ∧ τ < 1 ∧ 0 < τ ∧ ∀ i, ρ ≤ S.a i ∧ S.a i ≤ τ := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨x,hx⟩ := S.inhabited
  obtain ⟨i,_⟩ := S.cover x hx
  have hi : (Finset.univ : Finset I).Nonempty := ⟨i, Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ S.a hi
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image _ S.a hi
  exact ⟨_,_,S.pos j,S.lt k,S.pos k, fun l =>
    ⟨hj l (Finset.mem_univ _),hk l (Finset.mem_univ _)⟩⟩

lemma inside (w : List I) {x : X} (hx : x ∈ S.K) : S.word w x ∈ S.K := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact S.stable i _ ih

lemma diff (w : List I) (x y : X) :
    S.word w x - S.word w y = S.ratio w • S.rot w (x - y) := by
  induction w with
  | nil => simp [word,rot]
  | cons i w ih =>
    simp only [word, Function.comp_apply, f, add_sub_add_right_eq_sub, ← smul_sub,
      ← map_sub, ih, map_smul, smul_smul, ratio_cons, rot, LinearIsometryEquiv.trans_apply]

lemma dist_word (w : List I) (x y : X) :
    dist (S.word w x) (S.word w y) = S.ratio w * dist x y := by
  rw [dist_eq_norm, S.diff, norm_smul, Real.norm_of_nonneg (S.ratio_pos w).le,
    LinearIsometryEquiv.norm_map, dist_eq_norm]

lemma cylinder {x : X} (hx : x ∈ S.K) (n : ℕ) :
    ∃ u : Fin n → I, ∃ z ∈ S.K, S.word (List.ofFn u) z = x := by
  induction n generalizing x with
  | zero => exact ⟨Fin.elim0,x,hx,by simp [word]⟩
  | succ n ih =>
    obtain ⟨i,y,hy,rfl⟩ := S.cover x hx
    obtain ⟨u,z,hz,hu⟩ := ih hy
    refine ⟨Fin.cons i u,z,hz,?_⟩
    simp [List.ofFn_succ,word,hu,f]

lemma diameter : ∃ D : ℝ, 0 < D ∧ ∀ x ∈ S.K, ∀ y ∈ S.K, dist x y ≤ D := by
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp S.compact.isBounded
  exact ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun _ hx _ hy => (hD hx hy).trans (le_max_left _ _)⟩

open Filter Topology

lemma shrinks [Finite I] {w : ℕ → List I} (hw : Tendsto (fun n => (w n).length) atTop atTop) :
    Tendsto (fun n => S.ratio (w n)) atTop (𝓝 0) := by
  obtain ⟨_,τ,_,hτ,hp,h⟩ := S.bounds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hτ).comp hw)
    (fun n => (S.ratio_pos _).le) (fun n => S.ratio_bound _ fun i => (h i).2)

lemma same_limit {w : ℕ → List I} (hw : Tendsto (fun n => S.ratio (w n)) atTop (𝓝 0))
    {x y : ℕ → X} (hx : ∀ n, x n ∈ S.K) (hy : ∀ n, y n ∈ S.K)
    {z : X} (hz : Tendsto (fun n => S.word (w n) (y n)) atTop (𝓝 z)) :
    Tendsto (fun n => S.word (w n) (x n)) atTop (𝓝 z) := by
  obtain ⟨D,_,hd⟩ := S.diameter
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := (hw.mul_const D).add (tendsto_iff_dist_tendsto_zero.mp hz)
  rw [zero_mul,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) fun n => (dist_triangle _ (S.word (w n) (y n)) _).trans ?_
  rw [dist_word]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (hd _ (hx n) _ (hy n)) (S.ratio_pos _).le) le_rfl

end System
end Delayed
