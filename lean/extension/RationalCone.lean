import Similarities
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Section 6. Use uniqueness of the coordinates on a recurrent independent
support. Each coordinate is affine in n, so its slope is nonnegative. -/
noncomputable section
namespace Delayed.Cone
open Filter
variable {J : Type} (b : J → ℝ)

def total (s : Finset J) (c : J → ℚ) := ∑ i ∈ s, (c i : ℝ) * b i

def Free (s : Finset J) : Prop :=
  ∀ c : J → ℚ, total b s c = 0 → ∀ i ∈ s, c i ≤ 0

def InCone (s : Finset J) (x : ℝ) : Prop :=
  ∃ c : J → ℚ, (∀ i ∈ s, 0 ≤ c i) ∧ total b s c = x

lemma total_sub_mul (s : Finset J) (c d : J → ℚ) (k : ℚ) :
    total b s (fun i => c i - k * d i) = total b s c - (k : ℝ) * total b s d := by
  simp only [total,Rat.cast_sub,Rat.cast_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.mul_sum]

lemma reduce (s : Finset J) {x : ℝ} (h : InCone b s x) :
    ∃ t : Finset J, Free b t ∧ InCone b t x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases free : Free b s
    · exact ⟨s,free,h⟩
    unfold Free at free
    push Not at free
    obtain ⟨d,hd,j,hj,hpos⟩ := free
    obtain ⟨c,hc,he⟩ := h
    let P := s.filter fun i => 0 < d i
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image P (fun i => c i / d i)
      ⟨j,Finset.mem_filter.mpr ⟨hj,hpos⟩⟩
    obtain ⟨his,hip⟩ := Finset.mem_filter.mp hi
    let k := c i / d i
    have hk := div_nonneg (hc i his) hip.le
    let a := fun j => c j - k * d j
    have ha : a i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hip.ne').symm
    apply ih _ (Finset.erase_ssubset his)
    refine ⟨a,?_,?_⟩
    · intro l hl
      have hls := (Finset.mem_erase.mp hl).2
      apply sub_nonneg.mpr
      by_cases hdl : 0 < d l
      · exact (le_div_iff₀ hdl).mp (hmin l (Finset.mem_filter.mpr ⟨hls,hdl⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_gt hdl)).trans (hc l hls)
    · have ht : total b s a = x := by rw [show a = _ from rfl,total_sub_mul,hd,he]; ring
      unfold total at ht ⊢
      rw [← Finset.sum_erase_add _ _ his,ha,Rat.cast_zero,zero_mul,add_zero] at ht
      exact ht

lemma slope {s : Finset J} (free : Free b s) {a u : ℝ}
    (many : ∃ᶠ n : ℕ in atTop, InCone b s (n*a + u)) : InCone b s a := by
  obtain ⟨m,c,_,hc⟩ := many.exists
  obtain ⟨n,hn,d,_,hd⟩ := frequently_atTop.mp many (m+1)
  have hm : (m:ℝ) < n := by exact_mod_cast (show m < n by omega)
  let e := fun j => (d j - c j) / ((n:ℚ)-m)
  have he : total b s e = a := by
    have he' : total b s e = (total b s d - total b s c) / ((n:ℝ)-m) := by
      simp only [e,total,Rat.cast_mul,Rat.cast_inv,Rat.cast_sub,Rat.cast_natCast,
        ← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [he',hc,hd,div_eq_iff (sub_pos.mpr hm).ne']
    ring
  refine ⟨e,?_,he⟩
  intro i hi
  by_contra! neg
  obtain ⟨N,hN⟩ := exists_nat_gt (c i / (-e i) + m)
  obtain ⟨r,hr,f,hf,hfr⟩ := frequently_atTop.mp many N
  have rel : total b s (fun j => (f j - 1 * c j) - ((r:ℚ)-m) * e j) = 0 := by
    rw [total_sub_mul, total_sub_mul, hfr, hc, he, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast,
      Rat.cast_one]
    ring
  have hu := free _ rel _ hi
  have hl := (div_lt_iff₀ (neg_pos.mpr neg)).mp
    (lt_sub_iff_add_lt.mpr (hN.trans_le (Nat.cast_le.mpr hr)))
  linarith [hf _ hi]

theorem limit [Finite J] {a u : ℝ}
    (many : ∃ᶠ n : ℕ in atTop, ∃ s : Finset J, InCone b s (n*a + u)) :
    ∃ s : Finset J, InCone b s a := by
  have h : ∃ᶠ n : ℕ in atTop, ∃ s : Finset J, Free b s ∧ InCone b s (n*a+u) :=
    many.mono fun _ ⟨s,hs⟩ => reduce b s hs
  obtain ⟨s,hs⟩ := frequently_exists.mp h
  exact ⟨s,slope b hs.exists.choose_spec.1 (hs.mono fun _ h => h.2)⟩

end Delayed.Cone
#print axioms Delayed.Cone.limit
