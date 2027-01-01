import PrefixTree

noncomputable section
namespace Delayed.System
variable {I X J E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B α : ℝ}
  {S : System I X} {T : System J E}

lemma ratio_counts [Fintype J] [DecidableEq J] (T : System J E) (w : List J) :
    T.ratio w = ∏ j, T.a j ^ w.count j := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [ratio_cons,ih]
    calc
      _ = ∏ j, (if i = j then T.a j else 1) * T.a j ^ w.count j := by
        rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases he : i = j
        · subst j
          rw [List.count_cons_self,pow_succ',ite_eq_left rfl]
        rw [List.count_cons_of_ne he,ite_eq_right he,one_mul]


lemma rot_classes [FiniteDimensional ℝ E] (T : System J E) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∃ f : List J → Fin C, ∀ u v, f u = f v →
      ∀ x, ‖T.rot u x - T.rot v x‖ ≤ η*‖x‖ := by
  let R := fun w => (T.rot w).toLinearIsometry.toContinuousLinearMap
  obtain ⟨s,_,hs,h⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 1).finite_cover_balls
    (half_pos hη)
  let := hs.fintype
  have per (w : List J) : ∃ z : s, dist (R w) z.val < η/2 := by
    have hw : R w ∈ Metric.closedBall (0 : E →L[ℝ] E) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (T.rot w).toLinearIsometry.norm_toContinuousLinearMap_le
    obtain ⟨z,hz,hd⟩ := Set.mem_iUnion₂.mp (h hw)
    exact ⟨⟨z,hz⟩,hd⟩
  choose z hz using per
  refine ⟨_,fun w => Fintype.equivFin s (z w),?_⟩
  intro u v he x
  have hu := hz u
  rw [(Fintype.equivFin s).injective he] at hu
  have hd : dist (R u) (R v) ≤ η := by
    linarith [dist_triangle_right (R u) (R v) (z v).val,hz v]
  rw [dist_eq_norm] at hd
  exact ((R u - R v).le_opNorm x).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem Tree.classes [Fintype J] [FiniteDimensional ℝ E] (F : S.Tree T A B)
    (uniform : ∀ i, S.a i = α) (ha : 0 < α) (hp : 0 < A) (hab : A ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∃ C K : ℕ, ∀ n : ℕ, ∃ f : List J → Fin C × (J → Fin (K*(n+1)+1)),
      ∀ p : S.State T A B, ∀ u v : List I, u.length = n → v.length = n →
      f (F.suffix p u) = f (F.suffix p v) →
      T.ratio (F.suffix p u) = T.ratio (F.suffix p v) ∧
      ∀ x, ‖T.rot (F.suffix p u) x - T.rot (F.suffix p v) x‖ ≤ η*‖x‖ := by
  classical
  obtain ⟨C,r,hr⟩ := T.rot_classes hη
  obtain ⟨_,τ,_,ht,hτ,h⟩ := T.bounds
  have hb := hp.trans_le hab
  obtain ⟨K,hk⟩ := exists_pow_lt_of_lt_one (lt_min ha (div_pos hp hb)) ht
  refine ⟨C,K,fun n => ⟨fun w => (r w,fun j =>
    ⟨min (w.count j) (K*(n+1)),Nat.lt_succ_of_le (min_le_right _ _)⟩),?_⟩⟩
  intro p u v hu hv he
  have bound (a : List I) (hl : a.length = n) (j : J) :
      (F.suffix p a).count j ≤ K*(n+1) := by
    apply List.count_le_length.trans
    by_contra! long
    have low := (F.window_ratio hp p a).1
    rw [uniform_ratio uniform,hl] at low
    have hi := (T.ratio_bound (F.suffix p a) (fun i => (h i).2)).trans
      (pow_le_pow_of_le_one hτ.le ht.le long.le)
    rw [pow_mul,pow_succ] at hi
    have big := mul_lt_mul_of_pos_left (lt_min_iff.mp hk).2 (pow_pos ha n)
    have small := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pow_pos hτ _).le (lt_min_iff.mp hk).1.le n) (pow_pos hτ K).le
    apply (hi.trans_lt (small.trans_lt big)).not_ge
    rw [← mul_div_assoc,mul_comm (α^n)]
    exact low
  refine ⟨?_,hr _ _ (congrArg Prod.fst he)⟩
  rw [ratio_counts,ratio_counts]
  apply Finset.prod_congr rfl
  intro j _
  have eq := congrArg (fun b : Fin C × (J → Fin (K*(n+1)+1)) => (b.2 j).val) he
  change min _ _ = min _ _ at eq
  rw [min_eq_left (bound u hu j),min_eq_left (bound v hv j)] at eq
  rw [eq]

end Delayed.System
#print axioms Delayed.System.Tree.classes
