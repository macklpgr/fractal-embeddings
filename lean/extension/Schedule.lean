import WordGeometry

noncomputable section
namespace Delayed.System.Tree
variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : System I X} {T : System J E} {A B α η : ℝ}
  {F : S.Tree T A B} {h g : ℕ}

/-- A finite reference path divided into segments. The only choices are source
words. Their suffixes and all child maps are read from the original tree. -/
structure Schedule (F : S.Tree T A B) where
  n : ℕ
  s : Finset ℕ
  p : ℕ → S.State T A B
  u : ℕ → Bool → List I
  base : ℕ → S.K
  left : ℕ → ℕ
  valid : s ⊆ Finset.range n
  path : ∀ i < n, F.desc (p i) (u i false) = p (i+1)
  gaps : ∀ i < n, i ∉ s → u i true = u i false
  length : ∀ i < n, left i = (u i false).length + left (i+1)
  last : left n = 0

namespace Schedule
variable (W : Schedule F)

def w (i : ℕ) (a : Bool) := F.suffix (W.p i) (W.u i a)
def b (i : ℕ) := T.ratio (W.w i false)
def V (i : ℕ) (a : Bool) := T.rot (W.w i a)
def change (i : ℕ) : Parent X E :=
  (F.desc (W.p i) (W.u i true)).val - (W.p (i+1)).val
def score (i : ℕ) := ‖(W.p i).val.1‖
def tail (α : ℝ) (i : ℕ) := W.score i * α^(W.left i) / W.score W.n
def delta (α : ℝ) (i : ℕ) : Parent X E := (W.tail α (i+1))⁻¹ • W.change i
def cost (r : ℝ) (i : ℕ) := if i ∈ W.s then r else 0

/-- Precisely the bin and gap tests before transport. The exponent left(i+1)
is the number of symbols remaining, so the bin is T-e+h. -/
structure Available (α : ℝ) (h g : ℕ) (η : ℝ) : Prop where
  equal : ∀ i ∈ W.s, T.ratio (W.w i true) = W.b i
  turn : ∀ i ∈ W.s, ∀ y, ‖W.V i true y - W.V i false y‖ ≤ η*‖y‖
  upper : ∀ i ∈ W.s, ∀ x : S.K, ‖value (W.change i) x‖ ≤ α^(W.left (i+1)+h)
  lower : ∀ i ∈ W.s, α^(W.left (i+1)+h+1)/2 ≤ ‖value (W.change i) (W.base i)‖
  gap : ∀ i ∈ W.s, i+1 < W.n ∧ i+1 ∉ W.s ∧ g ≤ (W.u (i+1) false).length ∧
    ∃ y : S.K, S.restrictWord (W.u (i+1) false) y = W.base i

lemma same {i : ℕ} (hi : i < W.n) (hn : i ∉ W.s) (a : Bool) :
    W.u i a = W.u i false := by cases a; rfl; exact W.gaps i hi hn

lemma score_bounds (i : ℕ) : A ≤ W.score i ∧ W.score i ≤ B := (W.p i).property.2

lemma tail_pos (ha : 0 < α) (hp : 0 < A) (i : ℕ) : 0 < W.tail α i :=
  div_pos (mul_pos (hp.trans_le (W.score_bounds i).1) (pow_pos ha _))
    (hp.trans_le (W.score_bounds _).1)

lemma terminal (hp : 0 < A) (α : ℝ) : W.tail α W.n = 1 := by
  rw [tail,W.last,pow_zero,mul_one,div_self (hp.trans_le (W.score_bounds _).1).ne']

lemma product (uniform : ∀ i, S.a i = α) (i : ℕ) (hi : i < W.n) :
    W.tail α i = W.b i * W.tail α (i+1) := by
  have he := (F.segment (W.p i) (W.u i false)).scales
  rw [W.path i hi,uniform_ratio uniform] at he
  change W.score (i+1) * W.b i = W.score i * α^(W.u i false).length at he
  rw [tail,tail,W.length i hi,pow_add,← mul_assoc,← he]
  ring

lemma delta_value (α : ℝ) (i : ℕ) (x : X) :
    value (W.delta α i) x = (W.tail α (i+1))⁻¹ • value (W.change i) x :=
  (smul_add _ _ _).symm

lemma change_value (i : ℕ) (x : X) :
    value (W.change i) x = value (F.desc (W.p i) (W.u i true)).val x -
      value (W.p (i+1)).val x := by
  unfold value change
  exact (add_sub_add_comm _ _ _ _).symm

lemma delta_norm (ha : 0 < α) (hp : 0 < A) (i : ℕ) (x : X) :
    ‖value (W.delta α i) x‖ = ‖value (W.change i) x‖ / W.tail α (i+1) := by
  rw [delta_value,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (W.tail_pos ha hp _)).le,
    div_eq_inv_mul]

variable {W}
lemma Available.bound (a : W.Available α h g η) (ha : 0 < α) (hp : 0 < A)
    (i : ℕ) (hi : i < W.n) (x : S.K) :
    ‖value (W.delta α i) x‖ ≤ W.cost (B/A*α^h) i := by
  rw [W.delta_norm ha hp,cost]
  split
  next hs =>
    have hn := hp.trans_le (W.score_bounds W.n).1
    have hb := hn.trans_le (W.score_bounds W.n).2
    rw [div_le_iff₀ (W.tail_pos ha hp _),tail]
    refine (a.upper i hs x).trans ?_
    rw [pow_add]
    have hh : A*W.score W.n ≤ B*W.score (i+1) :=
      (mul_le_mul_of_nonneg_left (W.score_bounds W.n).2 hp.le).trans
        ((mul_comm A B).le.trans (mul_le_mul_of_nonneg_left (W.score_bounds _).1 hb.le))
    field_simp
    exact hh
  next hn =>
    rw [change_value,W.gaps i hi hn,W.path i hi,sub_self,norm_zero,zero_div]

lemma Available.large (a : W.Available α h g η) (ha : 0 < α) (hp : 0 < A)
    (i : ℕ) (hs : i ∈ W.s) :
    A*α/(2*B)*α^h ≤ ‖value (W.delta α i) (W.base i)‖ := by
  have hn := hp.trans_le (W.score_bounds W.n).1
  have hb := hn.trans_le (W.score_bounds W.n).2
  rw [W.delta_norm ha hp,le_div_iff₀ (W.tail_pos ha hp _),tail]
  refine le_trans ?_ (a.lower i hs)
  rw [pow_succ,pow_add]
  have hh : A*W.score (i+1) ≤ B*W.score W.n :=
    (mul_le_mul_of_nonneg_left (W.score_bounds (i+1)).2 hp.le).trans
      ((mul_comm A B).le.trans (mul_le_mul_of_nonneg_left (W.score_bounds _).1 hb.le))
  field_simp
  exact hh

end Schedule
end Delayed.System.Tree
