import Products
import Multiplicity

noncomputable section
open Metric
namespace Delayed.System

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : System J E)

/-- A bounded score sequence with the exact target suffix law. -/
structure Scores (α A B : ℝ) (a : ℕ → ℝ) : Prop where
  bounds : ∀ i, A ≤ a i ∧ a i ≤ B
  law : ∀ i j, i < j → ∃ w, a j * T.ratio w = a i * α^(j-i)

variable {T} {α A B : ℝ}

lemma Scores.floor {a : ℕ → ℝ} (h : T.Scores α A B a) (hp : 0 < α)
    (hb : 0 < B) {i j : ℕ} {w : List J} (he : a j * T.ratio w = a i * α^(j-i)) :
    A * α^(j-i) / B ≤ T.ratio w := by
  rw [div_le_iff₀ hb,mul_comm (T.ratio w)]
  exact (mul_le_mul_of_nonneg_right (h.bounds i).1 (pow_pos hp _).le).trans
    (he.ge.trans (mul_le_mul_of_nonneg_right (h.bounds j).2 (T.ratio_pos _).le))

variable (T) [Finite J]

lemma short_gap (ha : 0 < α) (ht : α < 1) (hA : 0 < A) (hab : A ≤ B)
    (bad : ¬ T.Resonates α) {L : ℕ} (hl : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ ∀ a, T.Scores α A B a → ∀ i j, i < j → j-i ≤ L →
      d ≤ dist (a j) (a i) := by
  classical
  let μ := A*α^L/B
  have hb := hA.trans_le hab
  have hμ : 0 < μ := by unfold μ; positivity
  have h1 : μ ≤ 1 := (div_le_one hb).mpr
    ((mul_le_of_le_one_right hA.le (pow_le_one₀ ha.le ht.le)).trans hab)
  let W := {w : List J // μ ≤ T.ratio w}
  let : Fintype W := (T.finite_suffix hμ).fintype
  let f := fun p : Fin L × W => A * |α^(p.1.val+1) - T.ratio p.2.val|
  have hf (p : Fin L × W) : 0 < f p := by
    apply mul_pos hA
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro he
    by_cases hn : p.2.val = []
    · rw [hn,ratio_nil] at he
      exact (pow_lt_one₀ ha.le ht (Nat.succ_ne_zero _)).ne he
    exact bad ⟨_,Nat.succ_pos _,_,hn,he⟩
  have ne : (Finset.univ : Finset (Fin L × W)).Nonempty :=
    ⟨(⟨0,hl⟩,⟨[],h1⟩),Finset.mem_univ _⟩
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image _ f ne
  refine ⟨_,hf z,?_⟩
  intro a hs i j hij hj
  obtain ⟨w,he⟩ := hs.law i j hij
  have hw : μ ≤ T.ratio w := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ht.le hj) hA.le) hb.le).trans
    (hs.floor ha hb he)
  refine (hz (⟨j-i-1,by omega⟩,⟨w,hw⟩) (Finset.mem_univ _)).trans ?_
  change A * |α^(j-i-1+1) - T.ratio w| ≤ _
  rw [show j-i-1+1 = j-i by omega,Real.dist_eq]
  calc
    _ ≤ a i * |α^(j-i) - T.ratio w| := mul_le_mul_of_nonneg_right
      (hs.bounds i).1 (abs_nonneg _)
    _ = |a j - a i| * T.ratio w := by
      rw [← abs_of_pos (hA.trans_le (hs.bounds i).1),← abs_mul,mul_sub,← he,← sub_mul,
        abs_mul,abs_of_pos (T.ratio_pos _),abs_of_pos (hA.trans_le (hs.bounds i).1)]
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (T.ratio_le _)

/-- Lemma 2 with an explicit additive loss, uniform over all score sequences. -/
theorem rare (ha : 0 < α) (ht : α < 1) (hA : 0 < A) (hab : A ≤ B)
    (bad : ¬ T.Resonates α) (S : Finset ℝ) :
    ∃ U : Set ℝ, IsOpen U ∧ (↑S : Set ℝ) ⊆ U ∧
      ∀ a, T.Scores α A B a → ∀ N : ℕ, ∀ s ⊆ Finset.range N, (∀ i ∈ s, a i ∈ U) →
        4*s.card ≤ N + 4*S.card := by
  classical
  let L := 4*S.card + 1
  have hl : 0 < L := Nat.succ_pos _
  obtain ⟨d,hd,hgap⟩ := T.short_gap ha ht hA hab bad hl
  refine ⟨⋃ c ∈ S, ball c (d/2), isOpen_biUnion (fun _ _ => isOpen_ball),?_,?_⟩
  · intro c hc
    exact Set.mem_iUnion₂.mpr ⟨c,hc,mem_ball_self (by positivity)⟩
  intro a hs N s hsub hU
  have pick (i : ℕ) : ∃ c : ℝ, i ∈ s → c ∈ S ∧ dist (a i) c < d/2 := by
    by_cases hi : i ∈ s
    · obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp (hU i hi)
      exact ⟨c,fun _ => ⟨hc,h⟩⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose c hc using pick
  let f := fun i => (c i,i/L)
  have injstep (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (he : f i = f j) : ¬ i < j := by
    intro hij
    have hq : i/L = j/L := congrArg Prod.snd he
    have hmul := congrArg (L * ·) hq
    have hji : j-i ≤ L := by
      have h1 := Nat.div_add_mod i L
      have h2 := Nat.div_add_mod j L
      have h3 := Nat.mod_lt j hl
      omega
    have hdist := hgap a hs i j hij hji
    have he' : c i = c j := congrArg Prod.fst he
    have h1 := (hc i hi).2
    rw [he',dist_comm] at h1
    linarith [(hc j hj).2,dist_triangle (a j) (c j) (a i)]
  have hinj : Set.InjOn f (↑s : Set ℕ) := fun i hi j hj he =>
    le_antisymm (le_of_not_gt (injstep j i hj hi he.symm)) (le_of_not_gt (injstep i j hi hj he))
  have card : s.card ≤ (S ×ˢ Finset.range (N/L+1)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨(hc _ hi).1,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp (hsub hi)).le))⟩
  rw [Finset.card_product,Finset.card_range] at card
  calc
    _ ≤ 4*(S.card*(N/L+1)) := Nat.mul_le_mul_left _ card
    _ = 4*S.card*(N/L) + 4*S.card := by ring
    _ ≤ N + 4*S.card := by
      apply Nat.add_le_add_right
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left (N/L) (show 4*S.card ≤ L from Nat.le_succ _)).trans
        (Nat.div_mul_le_self _ _)

end Delayed.System
#print axioms Delayed.System.rare
