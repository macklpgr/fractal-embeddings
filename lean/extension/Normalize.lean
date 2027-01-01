import AffineParents
import Chains

/-! Repeatedly remove a target letter while the derivative is small.
This gives a local stopping rule independent of a source address. -/
noncomputable section
namespace Delayed.System
variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : System I X) (T : System J E)

def pre (p : Parent X E) (u : List I) : Parent X E :=
  (S.ratio u • p.1.comp (S.rot u).toLinearIsometry.toContinuousLinearMap,
   value p (S.word u 0))

lemma pre_value (p : Parent X E) (u : List I) (x : X) :
    value (S.pre p u) x = value p (S.word u x) := by
  change S.ratio u • p.1 (S.rot u x) + (p.1 (S.word u 0) + p.2) = p.1 (S.word u x) + p.2
  rw [← add_assoc,← map_smul,← map_add,show S.ratio u • S.rot u x + S.word u 0 = _
    from S.affine u x]

lemma pre_norm (p : Parent X E) (u : List I) :
    ‖(S.pre p u).1‖ = ‖p.1‖ * S.ratio u := by
  unfold pre
  rw [norm_smul, Real.norm_of_nonneg (S.ratio_pos u).le,
    mul_comm ‖p.1‖]
  exact congrArg (S.ratio u * ·) (p.1.opNorm_comp_linearIsometryEquiv (S.rot u))

def post (p : Parent X E) (i : J) : Parent X E :=
  ((T.a i)⁻¹ • (T.U i).symm.toLinearIsometry.toContinuousLinearMap.comp p.1,
   (T.a i)⁻¹ • (T.U i).symm (p.2 - T.b i))

lemma post_norm (p : Parent X E) (i : J) :
    ‖(T.post p i).1‖ = ‖p.1‖ / T.a i := by
  unfold post
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (T.pos i)).le,
    div_eq_inv_mul]
  exact congrArg ((T.a i)⁻¹ * ·)
    (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp (T.U i).symm p.1)

lemma post_value (p : Parent X E) (i : J) (x : X) :
    T.f i (value (T.post p i) x) = value p x := by
  change T.a i • T.U i ((T.a i)⁻¹ • (T.U i).symm (p.1 x) +
    (T.a i)⁻¹ • (T.U i).symm (p.2 - T.b i)) + T.b i = p.1 x + p.2
  rw [← smul_add,← map_add,map_smul,LinearIsometryEquiv.apply_symm_apply,smul_smul,
    mul_inv_cancel₀ (T.pos i).ne',one_smul,add_assoc,sub_add_cancel]

lemma small_child {Δ D : ℝ} (gap : T.Gap Δ)
    (diam : ∀ x ∈ S.K, ∀ y ∈ S.K, dist x y ≤ D)
    (p : Parent X E) (into : Set.MapsTo (value p) S.K T.K)
    (small : ‖p.1‖ * D < Δ) :
    ∃ i, Set.MapsTo (value (T.post p i)) S.K T.K := by
  obtain ⟨x,hx⟩ := S.inhabited
  obtain ⟨i,a,ha,he⟩ := T.cover _ (into hx)
  refine ⟨i,?_⟩
  intro y hy
  have hd : dist (T.f i a) (value p y) ≤ ‖p.1‖ * D := by
    change T.f i a = _ at he
    rw [he]
    unfold value
    rw [dist_add_right,dist_eq_norm,← map_sub]
    exact (p.1.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact diam _ hx _ hy) (norm_nonneg _))
  obtain ⟨z,hz,hz',_⟩ := T.near_child gap small i ha (into hy) hd
  have h : T.f i (value (T.post p i) y) = T.f i z := (T.post_value _ _ _).trans hz'.symm
  have hinj : value (T.post p i) y = z := by
    have hh := T.dist_f i (value (T.post p i) y) z
    rw [h,dist_self] at hh
    exact dist_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (T.pos i).ne')
  rwa [hinj]

def Good (A B : ℝ) (p : Parent X E) : Prop :=
  Set.MapsTo (value p) S.K T.K ∧ A ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ B

structure Step (p q : Parent X E) (u : List I) (w : List J) : Prop where
  maps : ∀ x, T.word w (value q x) = value p (S.word u x)
  scales : ‖q.1‖ * T.ratio w = ‖p.1‖ * S.ratio u

lemma Step.append {S : System I X} {T : System J E} {p q r : Parent X E}
    {u v : List I} {w z : List J} (h : S.Step T p q u w) (h' : S.Step T q r v z) :
    S.Step T p r (u ++ v) (w ++ z) := by
  constructor
  · intro x
    rw [word_append,word_append,h'.maps,h.maps]
  · rw [ratio_append,ratio_append,mul_comm (T.ratio w),← mul_assoc,h'.scales,
      mul_right_comm,h.scales,mul_assoc]

lemma stop {A B ρ τ Δ D : ℝ} (gap : T.Gap Δ) (hD : 0 < D)
    (diam : ∀ x ∈ S.K, ∀ y ∈ S.K, dist x y ≤ D)
    (small : A * D < Δ) (hb : A ≤ B * ρ) (hB : 0 < B)
    (bounds : ∀ i, ρ ≤ T.a i ∧ T.a i ≤ τ) (ht : 0 < τ)
    (n : ℕ) (p : Parent X E) (into : Set.MapsTo (value p) S.K T.K)
    (lo : A * τ^n ≤ ‖p.1‖) (hi : ‖p.1‖ ≤ B) :
    ∃ w q, S.Good T A B q ∧ (∀ x, T.word w (value q x) = value p x) ∧
      ‖q.1‖ * T.ratio w = ‖p.1‖ := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero,mul_one] at lo
    exact ⟨[],p,⟨into,lo,hi⟩,fun _ => rfl,mul_one _⟩
  | succ n ih =>
    by_cases ok : A ≤ ‖p.1‖
    · exact ⟨[],p,⟨into,ok,hi⟩,fun _ => rfl,mul_one _⟩
    have hn := lt_of_not_ge ok
    obtain ⟨i,hp⟩ := S.small_child T gap diam p into
      ((mul_lt_mul_of_pos_right hn hD).trans small)
    have low : A*τ^n ≤ ‖(T.post p i).1‖ := by
      rw [post_norm,le_div_iff₀ (T.pos _)]
      rw [pow_succ,← mul_assoc] at lo
      by_cases h : 0 ≤ A
      · exact (mul_le_mul_of_nonneg_left (bounds i).2 (mul_nonneg h (pow_pos ht _).le)).trans lo
      exact ((not_le.mp h).not_ge (le_trans (norm_nonneg _) hn.le)).elim
    have high : ‖(T.post p i).1‖ ≤ B := by
      rw [post_norm,div_le_iff₀ (T.pos _)]
      exact hn.le.trans (hb.trans (mul_le_mul_of_nonneg_left (bounds i).1 hB.le))
    obtain ⟨w,q,hq,hf,he⟩ := ih _ hp low high
    refine ⟨i::w,q,hq,fun x => ?_,?_⟩
    · rw [word,Function.comp_apply,hf,post_value]
    · rw [ratio_cons,mul_comm (T.a i),← mul_assoc,he,post_norm,div_mul_cancel₀ _ (T.pos _).ne']

end Delayed.System

namespace Delayed.System
variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : System I X) (T : System J E)

def ClosedSteps (A B : ℝ) : Prop :=
  ∀ p, S.Good T A B p → ∀ u, ∃ w q, S.Good T A B q ∧ S.Step T p q u w

/-- A compact score interval containing the given embedding and stable under
normalization after every source word. -/
theorem normalize [Finite J] (ssc : T.SSC) (p : Parent X E)
    (into : Set.MapsTo (value p) S.K T.K) (nonzero : p.1 ≠ 0) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ S.Good T A B p ∧ S.ClosedSteps T A B := by
  obtain ⟨Δ,hΔ,gap⟩ := T.gap_exists ssc
  obtain ⟨D,hD,diam⟩ := S.diameter
  obtain ⟨ρ,τ,hρ,hτ,ht,bounds⟩ := T.bounds
  let A := min ‖p.1‖ (Δ / D / 2)
  let B := max ‖p.1‖ (A / ρ)
  have hA : 0 < A := lt_min (norm_pos_iff.mpr nonzero) (by positivity)
  have hab : A ≤ B := (min_le_left _ _).trans (le_max_left _ _)
  have hb : A ≤ B*ρ := (div_le_iff₀ hρ).mp (le_max_right _ _)
  have small : A*D < Δ := (lt_div_iff₀ hD).mp
    ((min_le_right _ _).trans_lt (half_lt_self (div_pos hΔ hD)))
  refine ⟨A,B,hA,hab,⟨into,min_le_left _ _,le_max_left _ _⟩,?_⟩
  intro q hq u
  have huv : Set.MapsTo (value (S.pre q u)) S.K T.K := by
    intro x hx
    rw [pre_value]
    exact hq.1 (S.inside _ hx)
  have hp : 0 < ‖(S.pre q u).1‖ := by
    rw [pre_norm]
    exact mul_pos (hA.trans_le hq.2.1) (S.ratio_pos _)
  have hi : ‖(S.pre q u).1‖ ≤ B := by
    rw [pre_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (S.ratio_le _)).trans hq.2.2
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hp hA) hτ
  have low : A*τ^n ≤ ‖(S.pre q u).1‖ := by
    rw [mul_comm]; exact ((lt_div_iff₀ hA).mp hn).le
  obtain ⟨w,r,hr,hf,he⟩ := S.stop T gap hD diam small hb (hA.trans_le hab)
    bounds ht n _ huv low hi
  exact ⟨w,r,hr,fun x => (hf x).trans (S.pre_value q u x),he.trans (S.pre_norm q u)⟩

end Delayed.System
#print axioms Delayed.System.normalize
