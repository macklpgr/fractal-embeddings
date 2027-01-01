import Quadrics
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
namespace Delayed

open Collision

variable {I X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option synthInstance.maxSize 4096

/-- Coefficients of the squared distance test, with no invertibility condition on L. -/
lemma sphere_test (L : X →ₗ[ℝ] E) (t : E) (r : ℝ) (hL : L ≠ 0) :
    ∃ p : Quad X, SymmetricQ p ∧ p ≠ 0 ∧ ∀ x, ‖L x + t‖ = r → evalQ p x = 0 := by
  let B := (innerₗ E).compl₁₂ L L
  let B' : X →L[ℝ] X →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  let l : X →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (((innerₗ E) t).comp L)
  refine ⟨(B',l+l,‖t‖^2-r^2),?_,?_,?_⟩
  · intro x y
    exact real_inner_comm (L y) (L x)
  · intro he
    have hb : B' = 0 := congrArg Prod.fst he
    apply hL
    ext x
    have hh : inner ℝ (L x) (L x) = 0 := by
      change B' x x = 0
      rw [hb]
      rfl
    rw [real_inner_self_eq_norm_sq] at hh
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  · intro x hx
    change inner ℝ (L x) (L x) + (inner ℝ t (L x) + inner ℝ t (L x)) +
      (‖t‖^2-r^2) = 0
    have he := real_inner_self_eq_norm_sq (L x+t)
    rw [hx,inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq t,
      real_inner_comm (L x) t] at he
    rw [real_inner_comm (L x) t]
    linarith

namespace System

variable (S : System I X)

def linear (w : List I) : X ≃ₗ[ℝ] X :=
  (S.rot w).toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ X _ (S.ratio_pos w).ne')

omit [FiniteDimensional ℝ X] in
lemma affine (w : List I) (x : X) : S.linear w x + S.word w 0 = S.word w x := by
  apply eq_sub_iff_add_eq.mp
  rw [S.diff,sub_zero]
  rfl

variable [Fintype I]

/-- Produce the released counting structure at a single common depth. -/
theorem sphere_blocks (span : S.Spans) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ∃ q : ℕ, 0 < q ∧ ∃ B : Blocks X E (Fin q → I), B.K = S.K ∧
      ∀ u x, B.A u x + B.b u = S.word (List.ofFn u) x := by
  obtain ⟨q,hq,avoid⟩ := S.quad_avoidance span
  refine ⟨q,hq,⟨S.K,fun u => S.linear (List.ofFn u),fun u => S.word (List.ofFn u) 0,
    ?_,?_⟩,rfl,fun u x => S.affine _ x⟩
  · intro u x hx
    rw [S.affine]
    exact S.inside _ hx
  · intro L t r hL
    obtain ⟨p,hs,hp,he⟩ := sphere_test L t r hL
    obtain ⟨u,hu⟩ := avoid p hs hp
    refine ⟨u,fun x hx hh => hu _ hx (he _ ?_)⟩
    rwa [S.affine] at hh

end System
end Delayed

namespace Delayed
open Collision
variable {I X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma transfer_sparse {A B : Type} {u : A → X} {v : B → X} {m : ℕ}
    (e : A ≃ B) (he : ∀ a, u a = v (e a)) (h : Sparse E v m) : Sparse E u m := by
  classical
  intro s L t r hL hs
  rw [← Finset.card_map (f := e.toEmbedding)]
  refine h _ L t r hL ?_
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  exact (he a ▸ hs a ha : ‖L (v (e a)) + t‖ = r)

namespace System

variable (S : System I X) [Fintype I]

def points (x : X) (n : ℕ) (u : Fin n → I) := S.word (List.ofFn u) x

lemma count_chunks {q : ℕ} (B : Blocks X E (Fin q → I)) (hk : B.K = S.K)
    (hf : ∀ u x, B.A u x + B.b u = S.word (List.ofFn u) x)
    {x : X} (hx : x ∈ S.K) (k r : ℕ) :
    Sparse E (S.points x (q*k+r)) ((Fintype.card I ^ q - 1)^k * Fintype.card I ^ r) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    intro s _ _ _ _ _
    simpa [Fintype.card_fun] using Finset.card_le_univ s
  | succ k ih =>
    have inside : ∀ i, S.points x (q*k+r) i ∈ B.K := fun i => hk.symm ▸ S.inside _ hx
    have hc := B.extend inside ih
    rw [Fintype.card_fun,Fintype.card_fin] at hc
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm (q*k+r), pow_succ', mul_assoc]
    refine transfer_sparse (Fin.appendEquiv q (q*k+r)).symm ?_ hc
    intro a
    rw [hf]
    unfold points
    rw [List.ofFn_add,S.word_append]
    rfl

variable [FiniteDimensional ℝ X]

theorem sphere_count (span : S.Spans) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ∃ q : ℕ, 0 < q ∧ ∀ x ∈ S.K, ∀ n : ℕ,
      Sparse E (S.points x n)
        ((Fintype.card I ^ q - 1) ^ (n/q) * Fintype.card I ^ (n%q)) := by
  obtain ⟨q,hq,B,hk,hf⟩ := S.sphere_blocks span E
  refine ⟨q,hq,fun x hx n => ?_⟩
  have hc := S.count_chunks B hk hf hx (n/q) (n%q)
  rwa [Nat.div_add_mod] at hc

end System
end Delayed

#print axioms Delayed.System.sphere_blocks
#print axioms Delayed.System.sphere_count
