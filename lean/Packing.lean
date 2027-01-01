import Std

/-!
Finite packing in Lemma 6 of "Affine embeddings of self-similar sets
by delayed substitutions".

At a fixed observation time, each possible start occurs once in one
length class. The input list to packLayer is sorted, without duplicates.
For block length n and required gap g, taking every (n+g)-th entry
suffices, even when some intervening integer starts are absent.
-/

namespace DelayedSubstitution

theorem gapAfterDrop (k : Nat) (x y : Nat) (xs : List Nat)
    (h : (x :: xs).Pairwise (· < ·)) (hy : y ∈ xs.drop k) :
    x + k + 1 ≤ y := by
  induction k generalizing x xs with
  | zero =>
    rw [List.drop_zero] at hy
    have := (List.pairwise_cons.mp h).1 y hy
    omega
  | succ k ih =>
    cases xs with
    | nil => simp at hy
    | cons z zs =>
      rw [List.drop_succ_cons] at hy
      have hz := (List.pairwise_cons.mp h).1 z (by simp)
      have := ih z zs (List.pairwise_cons.mp h).2 hy
      omega

theorem spaced (k : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    ∃ ys, List.Sublist ys xs ∧ ys.Pairwise (fun i j => i + k + 1 ≤ j) ∧
        xs.length ≤ (k+1) * ys.length := by
  generalize heq : xs.length = m
  induction m using Nat.strongRecOn generalizing xs with
  | ind m ih =>
    cases xs with
    | nil => exact ⟨[], by simp [← heq]⟩
    | cons x xs =>
      have hdrop := List.drop_sublist k xs
      have hlen : (xs.drop k).length < (x :: xs).length := by
        simp only [List.length_drop, List.length_cons]
        omega
      obtain ⟨ys, hys, hsep, hcount⟩ :=
        ih (xs.drop k).length (by rw [← heq]; exact hlen) (xs.drop k)
          ((List.pairwise_cons.mp h).2.sublist hdrop) rfl
      refine ⟨x :: ys, (hys.trans hdrop).cons_cons x, ?_, ?_⟩
      · exact List.pairwise_cons.mpr
          ⟨fun y hy => gapAfterDrop k x y xs h (hys.subset hy), hsep⟩
      · simp only [List.length_drop] at hcount
        rw [← heq]
        simp only [List.length_cons, Nat.mul_succ]
        omega

theorem packLayer (n g : Nat) (hn : 0 < n) (hg : g ≤ n)
    (starts : List Nat) (h : starts.Pairwise (· < ·)) :
    ∃ picked, List.Sublist picked starts ∧
        picked.Pairwise (fun i j => i + n + g ≤ j) ∧
        starts.length ≤ 2 * n * picked.length := by
  obtain ⟨ys, hs, hp, hc⟩ := spaced (n + g - 1) starts h
  exact ⟨ys, hs, hp.imp (by intro i j hij; omega),
    Nat.le_trans hc (Nat.mul_le_mul_right ys.length (by omega))⟩

#print axioms packLayer
end DelayedSubstitution
