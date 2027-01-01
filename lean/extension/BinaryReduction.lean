import Products
import SphereBlocks
import Chains

/-! A binary reduction using separated outer cylinders in the two possible orders. -/
noncomputable section
open Filter Topology
namespace Delayed.System

variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (S : System I X) (T : System J E)

lemma continuous_word (w : List I) : Continuous (S.word w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact (S.f_cont i).comp ih

lemma injective_word (w : List I) : Function.Injective (S.word w) := by
  intro a b he
  have h := S.dist_word w a b
  rw [he,dist_self] at h
  exact dist_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (S.ratio_pos _).ne')

/-- Two compact subpieces admit a compact invariant subsystem inside the source. -/
lemma binary_attractor (w : Bool → List I) :
    ∃ K ⊆ S.K, IsCompact K ∧ K.Nonempty ∧
      (∀ i x, x ∈ K → S.word (w i) x ∈ K) ∧
      ∀ y ∈ K, ∃ i, ∃ x ∈ K, S.word (w i) x = y := by
  let G := fun K : Set X => S.word (w false) '' K ∪ S.word (w true) '' K
  let K : ℕ → Set X := Nat.rec S.K (fun _ L => G L)
  have step (n : ℕ) (x : X) : x ∈ K (n+1) ↔ ∃ i, ∃ z ∈ K n, S.word (w i) z = x := by
    constructor
    · rintro (h | h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · rintro ⟨i,h⟩
      cases i
      · exact Or.inl h
      · exact Or.inr h
  have down (n : ℕ) : K (n+1) ⊆ K n := by
    induction n with
    | zero =>
      intro x hx
      obtain ⟨i,z,hz,rfl⟩ := (step 0 x).mp hx
      exact S.inside _ hz
    | succ n ih =>
      intro x hx
      obtain ⟨i,z,hz,rfl⟩ := (step (n+1) x).mp hx
      exact (step n _).mpr ⟨i,z,ih hz,rfl⟩
  have mono : Antitone K := antitone_nat_of_succ_le down
  have ne (n : ℕ) : (K n).Nonempty := by
    induction n with
    | zero => exact S.inhabited
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨_,(step n _).mpr ⟨false,_,hx,rfl⟩⟩
  have hc (n : ℕ) : IsCompact (K n) := by
    induction n with
    | zero => exact S.compact
    | succ n ih => exact (ih.image (S.continuous_word _)).union (ih.image (S.continuous_word _))
  have closed (n : ℕ) := (hc n).isClosed
  have sub : (⋂ n, K n) ⊆ S.K := Set.iInter_subset K 0
  refine ⟨_,sub,S.compact.of_isClosed_subset (isClosed_iInter closed) sub,
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K down ne (hc 0) closed,?_,?_⟩
  · intro i x hx
    apply Set.mem_iInter.mpr
    rintro (_|n)
    · exact S.inside _ (sub hx)
    · exact (step n _).mpr ⟨i,x,Set.mem_iInter.mp hx n,rfl⟩
  intro y hy
  have many : ∃ᶠ n : ℕ in atTop, ∃ i, ∃ z ∈ K n, S.word (w i) z = y :=
    (Eventually.of_forall fun n => (step n y).mp (Set.mem_iInter.mp hy (n+1))).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp many
  obtain ⟨_,z,_,he⟩ := hi.exists
  refine ⟨i,z,Set.mem_iInter.mpr ?_,he⟩
  intro n
  obtain ⟨m,hm,a,ha,h⟩ := frequently_atTop.mp hi n
  rw [S.injective_word _ (he.trans h.symm)]
  exact mono hm ha

lemma binary_system (w : Bool → List I) (hw : ∀ i, S.ratio (w i) < 1) :
    ∃ B : System Bool X, B.K ⊆ S.K ∧ (∀ i, B.a i = S.ratio (w i)) ∧
      ∀ i x, B.f i x = S.word (w i) x := by
  obtain ⟨K,sub,hk,ne,stable,cover⟩ := S.binary_attractor w
  refine ⟨⟨K,hk,ne,fun i => S.ratio (w i),fun _ => S.ratio_pos _,hw,
    fun i => S.rot (w i),fun i => S.word (w i) 0,?_,?_⟩,sub,fun _ => rfl,
    fun i x => S.affine _ _⟩
  · intro i x hx
    rw [show S.ratio (w i) • S.rot (w i) x + S.word (w i) 0 = _ from S.affine (w i) x]
    exact stable _ _ hx
  · intro y hy
    obtain ⟨i,x,hx,he⟩ := cover y hy
    exact ⟨i,x,hx,(S.affine _ _).trans he⟩

omit [NormedSpace ℝ E] in
lemma separate_words [Finite I] {F : X → E} (hc : Continuous F)
    {x y : X} (hx : x ∈ S.K) (hy : y ∈ S.K) (hne : F x ≠ F y) :
    ∃ u v, ∀ a ∈ S.K, ∀ b ∈ S.K, F (S.word u a) ≠ F (S.word v b) := by
  by_contra! bad
  choose u z hz hu using S.cylinder hx
  choose v t ht hv using S.cylinder hy
  let U := fun n => List.ofFn (u n)
  let V := fun n => List.ofFn (v n)
  choose a ha b hb he using fun n => bad (U n) (V n)
  have lu := S.same_limit (w := U) (S.shrinks (by simp [U]; exact tendsto_id)) ha hz
    (z := x) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hu n).symm))
  have lv := S.same_limit (w := V) (S.shrinks (by simp [V]; exact tendsto_id)) hb ht
    (z := y) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hv n).symm))
  exact hne (tendsto_nhds_unique (((hc.tendsto x).comp lu).congr' (Eventually.of_forall he))
    ((hc.tendsto y).comp lv))

end Delayed.System

namespace Delayed.System
open Filter
variable {I J X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (S : System I X) (T : System J E)
  [Finite I] [Finite J]

/-- A failure for any one source generator yields a binary failure, with the same
map, and the images of the two children separated even from each other. -/
theorem binary_counterexample {F : X → E} (hc : Continuous F)
    (into : Set.MapsTo F S.K T.K)
    {x y : X} (hx : x ∈ S.K) (hy : y ∈ S.K) (hne : F x ≠ F y)
    (i : I) (bad : ¬ T.Resonates (S.a i)) :
    ∃ B : System Bool X, B.K ⊆ S.K ∧ Set.MapsTo F B.K T.K ∧
      B.a false = B.a true ∧ ¬ T.Resonates (B.a false) ∧
      ∀ a ∈ B.K, ∀ b ∈ B.K, F (B.f false a) ≠ F (B.f true b) := by
  obtain ⟨u,v,sep⟩ := S.separate_words hc hx hy hne
  let b := S.ratio u * S.ratio v
  have hb : 0 < b := mul_pos (S.ratio_pos _) (S.ratio_pos _)
  have fail : ¬ (∃ᶠ n : ℕ in atTop, T.Resonates (S.a i^n*b)) :=
    fun h => bad (T.product_limit (S.pos i) (S.lt i) hb h)
  obtain ⟨n,hn,hbad⟩ := ((eventually_gt_atTop 0).and (not_frequently.mp fail)).exists
  let r := List.replicate n i
  let w := fun k : Bool => if k then v ++ (u ++ r) else u ++ (v ++ r)
  have ratio (k : Bool) : S.ratio (w k) = S.a i^n*b := by
    cases k <;> simp [w,ratio_append,r,ratio_replicate,b] <;> ring
  have hw (k : Bool) : S.ratio (w k) < 1 := by
    rw [ratio]
    exact (mul_le_of_le_one_right (pow_pos (S.pos i) n).le
      (show b ≤ 1 from (mul_le_of_le_one_right (S.ratio_pos _).le
        (S.ratio_le _)).trans (S.ratio_le _))).trans_lt
        (pow_lt_one₀ (S.pos i).le (S.lt i) hn.ne')
  obtain ⟨B,sub,ha,hf⟩ := S.binary_system w hw
  refine ⟨B,sub,fun _ h => into (sub h),by rw [ha,ha,ratio,ratio],by rwa [ha,ratio],?_⟩
  intro a hA c hB
  rw [hf,hf]
  change F (S.word (u ++ (v ++ r)) a) ≠ F (S.word (v ++ (u ++ r)) c)
  rw [S.word_append u (v ++ r),S.word_append v (u ++ r)]
  exact sep _ (S.inside _ (sub hA)) _ (S.inside _ (sub hB))

end Delayed.System
#print axioms Delayed.System.binary_counterexample
