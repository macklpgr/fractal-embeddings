import RationalCone

noncomputable section
namespace Delayed.System

open Filter Cone
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : System J E)

def Resonates (a : ℝ) : Prop := ∃ m : ℕ, 0 < m ∧ ∃ w : List J, w ≠ [] ∧ a^m = T.ratio w

def logs (i : J) := Real.log (T.a i)

lemma ratio_replicate (i : J) (n : ℕ) : T.ratio (List.replicate n i) = T.a i ^ n := by
  simp [ratio]

lemma word_log [Fintype J] (w : List J) : InCone T.logs Finset.univ (Real.log (T.ratio w)) := by
  classical
  induction w with
  | nil => exact ⟨fun _ => 0,fun _ _ => le_rfl, by simp [total]⟩
  | cons i w ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨fun j => c j + if i = j then 1 else 0,fun j hj =>
      add_nonneg (hc j hj) (by split <;> norm_num),?_⟩
    rw [ratio_cons,Real.log_mul (T.pos i).ne' (T.ratio_pos w).ne',← he,add_comm]
    simp [total,add_mul,Finset.sum_add_distrib,apply_ite Rat.cast,ite_mul,logs]

lemma resonance_cone [Fintype J] {a : ℝ} (ha : T.Resonates a) :
    InCone T.logs Finset.univ (Real.log a) := by
  obtain ⟨m,hm,w,_,hw⟩ := ha
  obtain ⟨c,hc,he⟩ := T.word_log w
  rw [← hw,Real.log_pow] at he
  refine ⟨fun j => (m:ℚ)⁻¹*c j,fun j hj => mul_nonneg (by positivity) (hc j hj),?_⟩
  simp only [total,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,mul_assoc,← Finset.mul_sum]
  rw [show (∑ i, (c i : ℝ) * T.logs i) = _ from he,inv_mul_cancel_left₀ (by positivity)]

lemma clear {q : ℚ} (hq : 0 ≤ q) {m : ℕ} (hm : q.den ∣ m) :
    ∃ k : ℕ, (m:ℝ) * (q:ℝ) = k := by
  obtain ⟨t,rfl⟩ := hm
  have he : (q.den:ℚ)*q = (q.num.toNat:ℚ) := by
    rw [← Int.cast_natCast q.num.toNat,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
    exact (mul_comm _ _).trans ((div_eq_iff (by exact_mod_cast q.den_pos.ne' :
      (q.den:ℚ) ≠ 0)).mp q.num_div_den).symm
  refine ⟨t*q.num.toNat,?_⟩
  have hr := congrArg (fun z : ℚ => (z:ℝ)) he
  simp only [Rat.cast_mul,Rat.cast_natCast] at hr
  rw [Nat.cast_mul,Nat.cast_mul,mul_comm (q.den:ℝ),mul_assoc,hr]

lemma cone_word {a : ℝ} (hp : 0 < a) (hlt : a < 1) {s : Finset J}
    (ha : InCone T.logs s (Real.log a)) : T.Resonates a := by
  classical
  obtain ⟨c,hc,he⟩ := ha
  let m := ∏ j ∈ s, (c j).den
  have hm : 0 < m := Finset.prod_pos fun _ _ => Rat.den_pos _
  have aux (t : Finset J) (ht : t ⊆ s) :
      ∃ w, Real.log (T.ratio w) = m * total T.logs t c := by
    induction t using Finset.induction_on with
    | empty => exact ⟨[],by simp [total]⟩
    | @insert j t hj ih =>
      obtain ⟨hjs,hts⟩ := Finset.insert_subset_iff.mp ht
      obtain ⟨w,hw⟩ := ih hts
      obtain ⟨k,hk⟩ := clear (hc j hjs) (m := m) (Finset.dvd_prod_of_mem _ hjs)
      refine ⟨List.replicate k j ++ w,?_⟩
      rw [ratio_append,Real.log_mul (T.ratio_pos _).ne' (T.ratio_pos _).ne',
        ratio_replicate,Real.log_pow,hw]
      unfold total
      rw [Finset.sum_insert hj,mul_add,← mul_assoc,hk]
      rfl
  obtain ⟨w,hw⟩ := aux s (Finset.Subset.refl _)
  rw [he,← Real.log_pow] at hw
  have eq : T.ratio w = a^m := Real.log_injOn_pos (T.ratio_pos w) (pow_pos hp m) hw
  refine ⟨m,hm,w,?_,eq.symm⟩
  intro hn
  rw [hn,ratio_nil] at eq
  exact (pow_lt_one₀ hp.le hlt hm.ne').ne eq.symm

/-- Only unboundedly many mixed exponents are required. -/
theorem product_limit [Finite J] {a b : ℝ} (hp : 0 < a) (hlt : a < 1) (hb : 0 < b)
    (h : ∃ᶠ n : ℕ in atTop, T.Resonates (a^n*b)) : T.Resonates a := by
  let := Fintype.ofFinite J
  have many : ∃ᶠ n : ℕ in atTop, ∃ s : Finset J,
      InCone T.logs s (n*Real.log a + Real.log b) := by
    apply h.mono
    intro n hn
    have he := T.resonance_cone hn
    rw [Real.log_mul (pow_pos hp _).ne' hb.ne',Real.log_pow] at he
    exact ⟨_,he⟩
  obtain ⟨_,hs⟩ := Cone.limit T.logs many
  exact T.cone_word hp hlt hs

end Delayed.System
#print axioms Delayed.System.product_limit
