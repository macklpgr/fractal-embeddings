import Schedule

/-! Instantiate the released simultaneous-substitution theorem with actual word pairs. -/
noncomputable section
namespace Delayed.System.Tree
variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : System I X} {T : System J E} {A B α η Δ C D : ℝ}
  {F : S.Tree T A B} {h g : ℕ} {W : Schedule F}

namespace Schedule.Available

variable (a : W.Available α h g η)
include a

lemma beta (i : ℕ) (hi : i < W.n) (e : Bool) :
    T.ratio (W.w i e) = W.b i := by
  cases e with
  | false => rfl
  | true =>
    by_cases hs : i ∈ W.s
    · exact a.equal i hs
    unfold Schedule.w
    rw [W.gaps i hi hs]
    rfl

lemma pullback (i : ℕ) (hi : i < W.n) (e : Bool) (x : S.K) :
    pull (W.b i) (W.V i e) (T.word (W.w i e) 0)
      (value (W.p i).val (S.restrictWord (W.u i e) x)) =
      value (F.desc (W.p i) (W.u i e)).val x := by
  rw [← a.beta i hi e]
  change T.inverse (W.w i e) (value (W.p i).val (S.word (W.u i e) x)) = _
  rw [← (F.segment (W.p i) (W.u i e)).maps]
  exact T.inverse_word _ _

lemma rotation (hη : 0 < η) (i : ℕ) (hi : i < W.n) (e : Bool) (x : E) :
    ‖W.V i e x - W.V i false x‖ ≤ W.cost η i * ‖x‖ := by
  by_cases hs : i ∈ W.s
  · rw [Schedule.cost,ite_eq_left hs]
    cases e with
    | false => rw [sub_self,norm_zero]; exact mul_nonneg hη.le (norm_nonneg _)
    | true => exact a.turn i hs x
  simp [Schedule.V,Schedule.w,W.same hi hs e,Schedule.cost,hs]

lemma through (ha : 0 < α) (ht : α < 1) (uniform : ∀ i, S.a i = α)
    (diam : ∀ x ∈ S.K, ∀ y ∈ S.K, dist x y ≤ D)
    (i : ℕ) (hm : W.cost (B/A*α^h) i ≠ 0) :
    i+1 < W.n ∧ ∀ e x, dist (S.restrictWord (W.u (i+1) e) x) (W.base i) ≤ α^g*D := by
  have hs : i ∈ W.s := by by_contra hn; simp [Schedule.cost,hn] at hm
  obtain ⟨hi,hn,hl,y,he⟩ := a.gap _ hs
  refine ⟨hi,?_⟩
  intro e x
  rw [W.same hi hn e,← he]
  change dist (S.word _ _) (S.word _ _) ≤ _
  rw [dist_word,uniform_ratio uniform]
  exact mul_le_mul (pow_le_pow_of_le_one ha.le ht.le hl)
    (diam _ x.property _ y.property) dist_nonneg (pow_pos ha _).le

/-- All global estimates are consequences of the local tests on unscaled changes. -/
def plan (ha : 0 < α) (ht : α < 1) (uniform : ∀ i, S.a i = α)
    (hp : 0 < A) (hη : 0 < η) (hd : 0 < Δ) (gap : T.Gap Δ)
    (hD : 0 < D)
    (diam : ∀ x ∈ S.K, ∀ y ∈ S.K, dist x y ≤ D)
    (hc : 0 < C) (ctrl : ∀ p : Parent X E, ∀ m : ℝ,
      (∀ x : S.K, ‖value p x‖ ≤ m) →
      ∀ x y : S.K, ‖value p x - value p y‖ ≤ m*C*dist x y) : Plan S.K E where
  n := W.n
  Y := T.K
  sep := Δ
  sep_pos := hd
  F i x := value (W.p i).val x
  source i e := S.restrictWord (W.u i e)
  V := W.V
  t i e := T.word (W.w i e) 0
  b := W.b
  r := W.tail α
  d i x := value (W.delta α i) x
  base := W.base
  mass := W.cost (B/A*α^h)
  turn := W.cost η
  lip := C
  gap := α^g*D
  lip_nn := hc.le
  gap_nn := by positivity
  ratio _ _ := ⟨T.ratio_pos _,T.ratio_le _⟩
  tail := W.product uniform
  terminal := W.terminal hp _
  bound := a.bound ha hp
  regular i hi := ctrl _ _ (a.bound ha hp i hi)
  turn_nn i _ := by unfold Schedule.cost; split; exact hη.le; exact le_rfl
  rotation := a.rotation hη
  nextGap i _ := a.through ha ht uniform diam i
  initial x := (W.p 0).property.1 x.property
  reference i hi e x := by
    rw [a.pullback i hi e x]
    exact (F.desc _ _).property.1 x.property
  update i hi e x := by
    rw [a.pullback i hi e x]
    cases e with
    | false => simp [W.path i hi]
    | true =>
      simp only [ite_true,W.delta_value,smul_smul,
        mul_inv_cancel₀ (W.tail_pos ha hp _).ne',one_smul,W.change_value,add_sub_cancel]
  separated i hi e y z := by
    rw [← a.beta i hi e]
    exact T.separated_word hd gap (W.w i e) y z

end Schedule.Available

/-- End of Section 5: in a genuine normalized tree one choice of the parameters
forbids all schedules satisfying the synchronized raw bin tests. -/
theorem obstruction [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [Finite J]
    (F : S.Tree T A B) (span : S.Spans) (uniform : ∀ i, S.a i = α)
    (hp : 0 < A) (hab : A ≤ B) (ssc : T.SSC) :
    ∃ M h g : ℕ, 0 < M ∧ 0 < h ∧ 0 < g ∧ ∃ η : ℝ, 0 < η ∧
      ∀ W : Schedule F, W.s.card = M → ¬ W.Available α h g η := by
  obtain ⟨x,hx⟩ := S.inhabited
  obtain ⟨i,_⟩ := S.cover x hx
  have ha : 0 < α := (S.pos i).trans_eq (uniform i)
  have ht : α < 1 := (uniform i).symm.trans_lt (S.lt i)
  obtain ⟨Δ,hd,gap⟩ := T.gap_exists ssc
  obtain ⟨C,hc,ctrl⟩ := S.affine_control span E
  obtain ⟨D,hD,diam⟩ := S.diameter
  have hb := hp.trans_le hab
  obtain ⟨M,h,g,hm,hh,hg,η,hη,no⟩ :=
    T.no_plan (X := S.K) (l := A*α/(2*B)) (R := B/A) (D := D)
      ssc ha ht (by positivity) (by positivity) hd hc.le
  refine ⟨M,h,g,hm,hh,hg,η,hη,?_⟩
  intro W hcard a
  let P := a.plan ha ht uniform hp hη hd gap hD diam hc ctrl
  refine no P rfl le_rfl le_rfl le_rfl W.s hcard ⟨W.valid,a.large ha hp,?_,?_,?_⟩
  · intro j hj
    exact (ite_eq_left hj : (if j ∈ W.s then B/A*α^h else (0:ℝ)) = _).le
  · intro j hj
    exact (ite_eq_left hj : (if j ∈ W.s then η else (0:ℝ)) = _).le
  · intro j _ hj
    exact ⟨ite_eq_right hj,ite_eq_right hj⟩

end Delayed.System.Tree
#print axioms Delayed.System.Tree.obstruction
