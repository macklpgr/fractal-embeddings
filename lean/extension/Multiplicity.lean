import AffineParents
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open Filter Topology
namespace Delayed

/-- Turn the exact integral cap into the power saving of Lemma 4. -/
lemma exponential_cap {q : ℕ} (hq : 0 < q) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ n : ℕ, 2*q ≤ n →
      (((2^q-1)^(n/q) * 2^(n%q) : ℕ) : ℝ) ≤ (2:ℝ)^((1-κ)*n) := by
  let f := fun k : ℝ => (2:ℝ)^((1-2*k)*q)
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : ((2^q-1 : ℕ) : ℝ) < f 0 := by
    simp only [f,mul_zero,sub_zero,one_mul,Real.rpow_natCast]
    exact_mod_cast Nat.sub_lt (by positivity : 0 < 2^q) Nat.one_pos
  have small : ∀ᶠ k : ℝ in 𝓝 0, k < 1 := Iio_mem_nhds (by norm_num)
  have large : ∀ᶠ k : ℝ in 𝓝 0, ((2^q-1 : ℕ) : ℝ) < f k :=
    (hc.tendsto 0) (Ioi_mem_nhds h0)
  obtain ⟨κ,hκ,hk,hf⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ k : ℝ in 𝓝[>] 0, k ∈ Set.Ioi 0).and
    ((small.and large).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨κ,hκ,hk,?_⟩
  intro n hn
  let m := n/q
  let r := n%q
  have hm : (q:ℝ)*m + r = n := by exact_mod_cast Nat.div_add_mod n q
  have hr : (r:ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt n hq).le
  have hn' : 2*(q:ℝ) ≤ n := by exact_mod_cast hn
  have hκ' : 0 < κ := hκ
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ f κ ^ m * (2:ℝ)^r := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_of_lt hf) m) (by positivity)
    _ = (2:ℝ)^(((1-2*κ)*q)*m+r) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [hm,mul_nonneg hκ'.le (show 0 ≤ 2*(q:ℝ)*m-n by linarith)]

namespace System
open Collision

variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : System I X) (T : System J E)

def children (x : X) (n : ℕ) (μ : ℝ) :
    Data X E (Fin n → I) {w : List J // μ ≤ T.ratio w} (Parent X E) where
  u := S.points x n
  L p := p.1.toLinearMap
  t p := p.2
  score p := ‖p.1‖
  same_score p q he := congrArg norm (show p.1 = q.1 from
    ContinuousLinearMap.ext fun y => DFunLike.congr_fun he y)
  score_cont := continuous_fst.norm
  β w := T.ratio w
  g w := T.word w
  sim w := T.dist_word w
  child u w p := T.inverse w (value p (S.points x n u))
  continuous _ w := (T.inverse_cont w).comp (value_cont _)
  identity _ _ _ := (T.word_inverse _ _).symm

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [Fintype I] [Finite J]

/-- Lemma 4 for actual similarities and the full family of affine parents.
The suffix floor can be arbitrarily small, fixed before the exceptional set. -/
theorem multiplicity (span : S.Spans) (binary : Fintype.card I = 2) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S.K,
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
      ∃ B : Finset ℝ, ∀ U : Set ℝ, IsOpen U → (↑B : Set ℝ) ⊆ U →
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Parent X E, Set.MapsTo (value p) S.K T.K → ‖p.1‖ ∉ U →
      ∀ (s : Finset (Fin n → I)) (w : (Fin n → I) → List J),
        (∀ u, μ ≤ T.ratio (w u)) →
        (∀ u ∈ s, ∀ v ∈ s, T.ratio (w u) = T.ratio (w v)) →
        (∀ u ∈ s, ∀ v ∈ s, dist (T.inverse (w u) (value p (S.points x n u)))
          (T.inverse (w v) (value p (S.points x n v))) ≤ δ) →
        (s.card : ℝ) ≤ (2:ℝ)^((1-κ)*n) := by
  obtain ⟨q,hq,hcount⟩ := S.sphere_count span E
  rw [binary] at hcount
  obtain ⟨κ,hκ,hk,cap⟩ := exponential_cap hq
  refine ⟨κ,hκ,hk,2*q,?_⟩
  intro n hn x hx μ hμ h1
  let := (T.finite_suffix hμ).fintype
  have : Nonempty {w : List J // μ ≤ T.ratio w} := ⟨⟨[],h1⟩⟩
  obtain ⟨K,hK,hm⟩ := S.parent_ball T span
  obtain ⟨B,hB⟩ := (S.children T x n μ).multiplicity (hcount x hx n) hK
  refine ⟨B,?_⟩
  intro U ho hu
  obtain ⟨δ,hd,hd'⟩ := hB U ho hu
  refine ⟨δ,hd,?_⟩
  intro p hp he s w hw hr hdist
  have hc := hd' p (hm p hp) he s (fun u => ⟨w u,hw u⟩) hr hdist
  exact le_trans (Nat.cast_le.mpr hc) (cap n hn)

end System
end Delayed

#print axioms Delayed.System.multiplicity
