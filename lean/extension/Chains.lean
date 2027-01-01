import Similarities
import Substitutions
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace Delayed

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reachability by steps of length at most ε within K, by its induction principle. -/
def Reach (K : Set E) (ε : ℝ) (x y : E) : Prop :=
  ∀ D : Set E, x ∈ D → (∀ u ∈ K, u ∈ D → ∀ v ∈ K, dist u v ≤ ε → v ∈ D) → y ∈ D

namespace System
variable (T : System J E)

def SSC := ∀ i j, i ≠ j → Disjoint (T.f i '' T.K) (T.f j '' T.K)

def Gap (Δ : ℝ) := ∀ i j, i ≠ j → ∀ a ∈ T.K, ∀ b ∈ T.K, Δ ≤ dist (T.f i a) (T.f j b)

lemma f_cont (i : J) : Continuous (T.f i) :=
  ((T.U i).continuous.const_smul _).add continuous_const

lemma dist_f (i : J) (a b : E) : dist (T.f i a) (T.f i b) = T.a i * dist a b := by
  simpa [word] using T.dist_word [i] a b

theorem gap_exists [Finite J] (ssc : T.SSC) : ∃ Δ : ℝ, 0 < Δ ∧ T.Gap Δ := by
  classical
  let := Fintype.ofFinite J
  have per : ∀ z : J × J, ∃ d : ℝ, 0 < d ∧ (z.1 ≠ z.2 →
      ∀ a ∈ T.K, ∀ b ∈ T.K, d ≤ dist (T.f z.1 a) (T.f z.2 b)) := by
    rintro ⟨i,j⟩
    by_cases he : i = j
    · exact ⟨1,one_pos,fun h => (h he).elim⟩
    let f := fun p : E × E => dist (T.f i p.1) (T.f j p.2)
    have hc : Continuous f := ((T.f_cont i).comp continuous_fst).dist
      ((T.f_cont j).comp continuous_snd)
    obtain ⟨⟨x,y⟩,hxy,hm⟩ := (T.compact.prod T.compact).exists_isMinOn
      (T.inhabited.prod T.inhabited) hc.continuousOn
    refine ⟨f (x,y),dist_pos.mpr ?_,fun _ a ha b hb => hm (show (a,b) ∈ T.K ×ˢ T.K from ⟨ha,hb⟩)⟩
    intro h
    exact Set.disjoint_left.mp (ssc i j he) ⟨x,hxy.1,rfl⟩ ⟨y,hxy.2,h.symm⟩
  choose d hd h using per
  obtain ⟨x,hx⟩ := T.inhabited
  obtain ⟨i,_⟩ := T.cover x hx
  have nonempty : (Finset.univ : Finset (J × J)).Nonempty := ⟨(i,i),Finset.mem_univ _⟩
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image _ d nonempty
  exact ⟨_,hd z,fun j k hne a ha b hb =>
    (hz (j,k) (Finset.mem_univ _)).trans (h (j,k) hne a ha b hb)⟩

lemma near_child {Δ ε : ℝ} (gap : T.Gap Δ) (small : ε < Δ)
    (i : J) {x y : E} (hx : x ∈ T.K) (hy : y ∈ T.K) (hd : dist (T.f i x) y ≤ ε) :
    ∃ z ∈ T.K, T.f i z = y ∧ dist x z ≤ ε / T.a i := by
  obtain ⟨j,z,hz,rfl⟩ := T.cover y hy
  have he : i = j := by
    by_contra hn
    exact small.not_ge ((gap i j hn _ hx _ hz).trans hd)
  subst j
  refine ⟨z,hz,rfl,?_⟩
  rw [le_div_iff₀ (T.pos _),mul_comm,← T.dist_f]
  exact hd

lemma lift_reach {Δ ε : ℝ} (gap : T.Gap Δ) (small : ε < Δ)
    (i : J) {x y : E} (hx : x ∈ T.K) (hr : Reach T.K ε (T.f i x) y) :
    ∃ z ∈ T.K, T.f i z = y ∧ Reach T.K (ε / T.a i) x z := by
  apply hr {b | ∃ z ∈ T.K, T.f i z = b ∧ Reach T.K (ε / T.a i) x z}
  · exact ⟨x,hx,rfl,fun _ h _ => h⟩
  rintro _ _ ⟨u,hu,rfl,hr'⟩ v hv hd
  obtain ⟨z,hz,he,h⟩ := T.near_child gap small i hu hv hd
  exact ⟨z,hz,he,fun D hD step => step _ hu (hr' D hD step) _ hz h⟩

/-- A uniform chain bound obtained by pulling a small chain into a child. -/
theorem chain_bound [Finite J] (ssc : T.SSC) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ x ∈ T.K, ∀ y ∈ T.K,
      Reach T.K ε x y → dist x y ≤ C * ε := by
  obtain ⟨Δ,hΔ,gap⟩ := T.gap_exists ssc
  obtain ⟨D,hD,diam⟩ := T.diameter
  obtain ⟨_,τ,_,ht,hp,h⟩ := T.bounds
  let C := D/Δ
  have aux (n : ℕ) (ε : ℝ) (x : E) (hx : x ∈ T.K) (y : E) (hy : y ∈ T.K)
      (hr : Reach T.K ε x y) : dist x y ≤ C * ε ∨ dist x y ≤ τ^n * D := by
    induction n generalizing ε x y with
    | zero => exact Or.inr (by simpa using diam x hx y hy)
    | succ n ih =>
      by_cases small : ε < Δ
      · obtain ⟨i,a,ha,rfl⟩ := T.cover x hx
        obtain ⟨b,hb,rfl,hr'⟩ := T.lift_reach gap small i ha hr
        change dist (T.f i a) (T.f i b) ≤ _ ∨ dist (T.f i a) (T.f i b) ≤ _
        rw [dist_f]
        rcases ih _ a ha b hb hr' with hu | hu
        · left
          refine (mul_le_mul_of_nonneg_left hu (T.pos i).le).trans_eq ?_
          have := T.pos i
          field_simp
        · right
          rw [pow_succ',mul_assoc]
          exact mul_le_mul (h i).2 hu dist_nonneg hp.le
      · left
        exact (diam _ hx _ hy).trans ((div_mul_cancel₀ D hΔ.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left (le_of_not_gt small) (div_pos hD hΔ).le))
  refine ⟨C,div_pos hD hΔ,?_⟩
  intro ε hε x hx y hy hr
  by_cases he : x = y
  · rw [he,dist_self]
    exact mul_nonneg (div_pos hD hΔ).le hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (dist_pos.mpr he) hD) ht
  exact (aux n ε x hx y hy hr).resolve_right (not_le.mpr ((lt_div_iff₀ hD).mp hn))

end System
end Delayed
