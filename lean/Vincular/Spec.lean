/-
The list-based definitions of `Vincular.Main` agree with the textbook positional definitions.
-/
import Vincular.Main

namespace Vincular

theorem length_adj : ∀ w : List ℕ, (adj w).length = w.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: c :: l => by
    rw [adj_cons_cons, List.length_cons, length_adj (c :: l)]
    simp

theorem getElem_adj : ∀ (w : List ℕ) (i : ℕ) (h : i < (adj w).length),
    (adj w)[i] = (w[i]'(by rw [length_adj] at h; omega), w[i + 1]'(by rw [length_adj] at h; omega))
  | [], i, h => by simp at h
  | [_], i, h => by simp at h
  | a :: c :: l, 0, _ => by simp
  | a :: c :: l, i + 1, h => by
    have := getElem_adj (c :: l) i (by simpa using h)
    simpa using this

/-- Positional form of 13-24 avoidance: there are no positions `i < j` (necessarily
`i + 1 < j`) with `w i < w j < w (i+1) < w (j+1)`. -/
theorem avoids1324_iff (w : List ℕ) :
    Avoids1324 w ↔ ∀ (i j : ℕ) (hij : i < j) (hj : j + 1 < w.length),
      ¬ (w[i] < w[j] ∧ w[j] < w[i + 1] ∧ w[i + 1] < w[j + 1]) := by
  unfold Avoids1324
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij hj
    have hl := length_adj w
    have := h i j (by omega) (by omega) hij
    rw [getElem_adj, getElem_adj] at this
    exact this
  · intro h i j hi hj hij
    rw [getElem_adj, getElem_adj]
    rw [length_adj] at hj
    exact h i j hij (by omega)

/-- Positional form of 24-13 avoidance: there are no positions `i < j` (necessarily
`i + 1 < j`) with `w j < w i < w (j+1) < w (i+1)`. -/
theorem avoids2413_iff (w : List ℕ) :
    Avoids2413 w ↔ ∀ (i j : ℕ) (hij : i < j) (hj : j + 1 < w.length),
      ¬ (w[j] < w[i] ∧ w[i] < w[j + 1] ∧ w[j + 1] < w[i + 1]) := by
  unfold Avoids2413
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij hj
    have hl := length_adj w
    have := h i j (by omega) (by omega) hij
    rw [getElem_adj, getElem_adj] at this
    exact this
  · intro h i j hi hj hij
    rw [getElem_adj, getElem_adj]
    rw [length_adj] at hj
    exact h i j hij (by omega)

/-- `perms n` is exactly the set of words that are rearrangements of `0, …, n-1`; there are
`n!` of them. -/
theorem card_perms (n : ℕ) : (perms n).card = n.factorial := by
  rw [perms, List.card_toFinset, List.Nodup.dedup (List.nodup_permutations _ List.nodup_range),
    List.length_permutations, List.length_range]

instance : DecidablePred Avoids1324 := fun w => by unfold Avoids1324 LowCross; infer_instance
instance : DecidablePred Avoids2413 := fun w => by unfold Avoids2413 LowCross; infer_instance

/-- Sanity check of the definitions on the two patterns themselves. -/
example : ¬ Avoids1324 [0, 2, 1, 3] ∧ Avoids2413 [0, 2, 1, 3] ∧
    Avoids1324 [1, 3, 0, 2] ∧ ¬ Avoids2413 [1, 3, 0, 2] := by decide

end Vincular
