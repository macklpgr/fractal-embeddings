import Normalize
import RareVisits

/-! A deterministic tree of normalized parents. No separation or injectivity of
the coding map of the source is used. -/
noncomputable section
namespace Delayed.System
variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : System I X) (T : System J E)

abbrev State (A B : ℝ) := {p : Parent X E // S.Good T A B p}

structure Tree (A B : ℝ) where
  next : S.State T A B → I → S.State T A B
  tag : S.State T A B → I → List J
  step : ∀ p i, S.Step T p.val (next p i).val [i] (tag p i)

variable {S T} {A B α : ℝ}

def ClosedSteps.tree (h : S.ClosedSteps T A B) : S.Tree T A B where
  tag p i := (h p p.property [i]).choose
  next p i := ⟨(h p p.property [i]).choose_spec.choose,
    (h p p.property [i]).choose_spec.choose_spec.1⟩
  step p i := (h p p.property [i]).choose_spec.choose_spec.2

lemma uniform_ratio (ha : ∀ i, S.a i = α) (w : List I) : S.ratio w = α^w.length := by
  induction w with
  | nil => simp
  | cons i w ih => rw [List.length_cons,pow_succ',ratio_cons,ha,ih]

namespace Tree
variable (F : S.Tree T A B)

def desc (p : S.State T A B) : List I → S.State T A B
  | [] => p
  | i::w => desc (F.next p i) w

def suffix (p : S.State T A B) : List I → List J
  | [] => []
  | i::w => F.tag p i ++ suffix (F.next p i) w

lemma segment (p : S.State T A B) (u : List I) :
    S.Step T p.val (F.desc p u).val u (F.suffix p u) := by
  induction u generalizing p with
  | nil => exact ⟨fun _ => rfl,rfl⟩
  | cons i u ih => exact (F.step p i).append (ih _)

lemma desc_append (p : S.State T A B) (u v : List I) :
    F.desc p (u ++ v) = F.desc (F.desc p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih => exact ih _

lemma suffix_append (p : S.State T A B) (u v : List I) :
    F.suffix p (u ++ v) = F.suffix p u ++ F.suffix (F.desc p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append,suffix,desc,ih,List.append_assoc]

def path (p : S.State T A B) (ξ : ℕ → I) : ℕ → S.State T A B
  | 0 => p
  | n+1 => F.next (path p ξ n) (ξ n)

lemma scores (ha : ∀ i, S.a i = α) (p : S.State T A B) (ξ : ℕ → I) :
    T.Scores α A B (fun i => ‖(F.path p ξ i).val.1‖) := by
  refine ⟨fun i => (F.path p ξ i).property.2,?_⟩
  intro i j hij
  have aux (k : ℕ) : ∃ w, ‖(F.path p ξ (i+k)).val.1‖ * T.ratio w =
      ‖(F.path p ξ i).val.1‖ * α^k := by
    induction k with
    | zero => exact ⟨[],by simp⟩
    | succ k ih =>
      obtain ⟨w,hw⟩ := ih
      have he := (F.step (F.path p ξ (i+k)) (ξ (i+k))).scales
      rw [uniform_ratio ha,List.length_singleton,pow_one] at he
      refine ⟨w ++ F.tag (F.path p ξ (i+k)) (ξ (i+k)),?_⟩
      rw [← Nat.add_assoc,path,ratio_append,mul_comm (T.ratio w),← mul_assoc,he,
        mul_right_comm,hw,mul_assoc,pow_succ]
  simpa [Nat.add_sub_of_le hij.le] using aux (j-i)

lemma window_ratio (hA : 0 < A) (p : S.State T A B) (u : List I) :
    A*S.ratio u/B ≤ T.ratio (F.suffix p u) ∧ T.ratio (F.suffix p u) ≤ B*S.ratio u/A := by
  obtain ⟨l,h⟩ := p.property.2
  obtain ⟨l',h'⟩ := (F.desc p u).property.2
  have he := (F.segment p u).scales
  have hb := (hA.trans_le l).trans_le h
  rw [div_le_iff₀ hb,le_div_iff₀ hA,mul_comm _ B,mul_comm _ A]
  exact ⟨(mul_le_mul_of_nonneg_right l (S.ratio_pos _).le).trans
    (he.ge.trans (mul_le_mul_of_nonneg_right h' (T.ratio_pos _).le)),
    (mul_le_mul_of_nonneg_right l' (T.ratio_pos _).le).trans
    (he.le.trans (mul_le_mul_of_nonneg_right h (S.ratio_pos _).le))⟩

end Tree
end Delayed.System
#print axioms Delayed.System.Tree.scores
