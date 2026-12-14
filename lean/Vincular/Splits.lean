/-
Segmentations of a list into nonempty consecutive pieces, and the inclusion–exclusion
identity for adjacent pairs.
-/
import Mathlib.Tactic
import Mathlib.Data.List.SplitBy
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Vincular

variable {β : Type*} [DecidableEq β]

/-- Start a new piece containing only `x`. -/
def consNew (x : β) (L : List (List β)) : List (List β) := [x] :: L

/-- Add `x` to the first piece. -/
def consJoin (x : β) : List (List β) → List (List β)
  | [] => []
  | s :: r => (x :: s) :: r

/-- All ways of cutting a list into nonempty consecutive pieces. -/
def splits : List β → Finset (List (List β))
  | [] => {[]}
  | [x] => {[[x]]}
  | x :: y :: l => (splits (y :: l)).image (consNew x) ∪ (splits (y :: l)).image (consJoin x)

theorem mem_splits : ∀ (l : List β) (L : List (List β)),
    L ∈ splits l ↔ [] ∉ L ∧ L.flatten = l
  | [], L => by
    simp only [splits, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      cases L with
      | nil => rfl
      | cons s r =>
        simp only [List.flatten_cons, List.append_eq_nil_iff] at h2
        exact absurd (h2.1 ▸ List.mem_cons_self) h1
  | [x], L => by
    simp only [splits, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h1, h2⟩
      cases L with
      | nil => simp at h2
      | cons s r =>
        cases s with
        | nil => exact absurd List.mem_cons_self h1
        | cons a s =>
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq,
            List.append_eq_nil_iff] at h2
          obtain ⟨rfl, rfl, h3⟩ := h2
          cases r with
          | nil => rfl
          | cons t r =>
            simp only [List.flatten_cons, List.append_eq_nil_iff] at h3
            exact absurd (by rw [h3.1]; simp) h1
  | x :: y :: l, L => by
    have ih := mem_splits (y :: l)
    simp only [splits, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨L', hL', rfl⟩ | ⟨L', hL', rfl⟩)
      · obtain ⟨h1, h2⟩ := (ih L').1 hL'
        simp [consNew, h2, h1]
      · obtain ⟨h1, h2⟩ := (ih L').1 hL'
        cases L' with
        | nil => simp at h2
        | cons s r =>
          simp only [List.mem_cons, not_or] at h1
          simp only [List.flatten_cons] at h2
          simp [consJoin, h2, h1.2]
    · rintro ⟨h1, h2⟩
      cases L with
      | nil => simp at h2
      | cons s r =>
        simp only [List.mem_cons, not_or] at h1
        cases s with
        | nil => exact absurd rfl h1.1
        | cons a s =>
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, h3⟩ := h2
          cases s with
          | nil =>
            left
            exact ⟨r, (ih r).2 ⟨h1.2, by simpa using h3⟩, rfl⟩
          | cons b s =>
            right
            refine ⟨(b :: s) :: r, (ih _).2 ⟨?_, by simpa using h3⟩, rfl⟩
            simp [h1.2]

/-- Elements of `splits (y :: l)` have the form `(y :: s) :: r`. -/
theorem splits_cons_form {y : β} {l : List β} {L : List (List β)} (h : L ∈ splits (y :: l)) :
    ∃ s r, L = (y :: s) :: r := by
  obtain ⟨h1, h2⟩ := (mem_splits _ _).1 h
  cases L with
  | nil => simp at h2
  | cons s r =>
    cases s with
    | nil => exact absurd List.mem_cons_self h1
    | cons a s =>
      simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at h2
      exact ⟨s, r, by rw [h2.1]⟩

/-- Inclusion–exclusion: the signed number of segmentations of `L` into `R`-chains is
`(-1) ^ L.length` if no two adjacent elements of `L` are `R`-related, and `0` otherwise. -/
theorem sum_splits_chain (R : β → β → Prop) [DecidableRel R] : ∀ L : List β,
    ∑ S ∈ (splits L).filter (fun S => ∀ s ∈ S, s.IsChain R), (-1 : ℤ) ^ S.length =
      if L.IsChain (fun a b => ¬ R a b) then (-1) ^ L.length else 0
  | [] => by simp [splits, Finset.filter_singleton]
  | [x] => by simp [splits, Finset.filter_singleton]
  | x :: y :: l => by
    have ih := sum_splits_chain R (y :: l)
    have hdisj : Disjoint ((splits (y :: l)).image (consNew x))
        ((splits (y :: l)).image (consJoin x)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨A, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨B, hB, hAB⟩ := Finset.mem_image.1 h2
      obtain ⟨s, r, rfl⟩ := splits_cons_form hB
      simp [consNew, consJoin] at hAB
    have hinj1 : Set.InjOn (consNew x) (splits (y :: l) : Set (List (List β))) := by
      intro A _ B _ h
      simpa [consNew] using h
    have hinj2 : Set.InjOn (consJoin x) (splits (y :: l) : Set (List (List β))) := by
      intro A hA B hB h
      obtain ⟨s, r, rfl⟩ := splits_cons_form hA
      obtain ⟨s', r', rfl⟩ := splits_cons_form hB
      simpa [consJoin] using h
    rw [splits, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj),
      Finset.filter_image, Finset.filter_image,
      Finset.sum_image (fun a ha b hb h => hinj1 (Finset.mem_filter.1 ha).1
        (Finset.mem_filter.1 hb).1 h),
      Finset.sum_image (fun a ha b hb h => hinj2 (Finset.mem_filter.1 ha).1
        (Finset.mem_filter.1 hb).1 h)]
    have e1 : (splits (y :: l)).filter (fun S => ∀ s ∈ consNew x S, s.IsChain R) =
        (splits (y :: l)).filter (fun S => ∀ s ∈ S, s.IsChain R) := by
      apply Finset.filter_congr
      intro S _
      simp [consNew]
    have e2 : (splits (y :: l)).filter (fun S => ∀ s ∈ consJoin x S, s.IsChain R) =
        if R x y then (splits (y :: l)).filter (fun S => ∀ s ∈ S, s.IsChain R) else ∅ := by
      split_ifs with hR
      · apply Finset.filter_congr
        intro S hS
        obtain ⟨s, r, rfl⟩ := splits_cons_form hS
        simp [consJoin, List.isChain_cons_cons, hR]
      · apply Finset.filter_eq_empty_iff.2
        intro S hS
        obtain ⟨s, r, rfl⟩ := splits_cons_form hS
        simp [consJoin, List.isChain_cons_cons, hR]
    have e3 : ∀ S ∈ (splits (y :: l)).filter (fun S => ∀ s ∈ S, s.IsChain R),
        (-1 : ℤ) ^ (consJoin x S).length = (-1) ^ S.length := by
      intro S hS
      obtain ⟨s, r, rfl⟩ := splits_cons_form (Finset.mem_filter.1 hS).1
      simp [consJoin]
    rw [e1, e2]
    have t1 : ∑ S ∈ (splits (y :: l)).filter (fun S => ∀ s ∈ S, s.IsChain R),
        (-1 : ℤ) ^ (consNew x S).length =
        -∑ S ∈ (splits (y :: l)).filter (fun S => ∀ s ∈ S, s.IsChain R), (-1 : ℤ) ^ S.length := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S _
      simp [consNew, pow_succ]
    rw [t1]
    by_cases hR : R x y
    · rw [if_pos hR, Finset.sum_congr rfl e3, if_neg (by simp [List.isChain_cons_cons, hR])]
      ring
    · rw [if_neg hR, Finset.sum_empty, ih, add_zero]
      by_cases hc : (y :: l).IsChain (fun a b => ¬ R a b)
      · rw [if_pos hc, if_pos (by simp [List.isChain_cons_cons, hR, hc])]
        simp [pow_succ]
      · rw [if_neg hc, if_neg (by simp [List.isChain_cons_cons, hc])]
        simp

end Vincular
