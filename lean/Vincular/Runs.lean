/-
Adjacent pairs of a word, and how they distribute over a concatenation of ascending runs.
-/
import Mathlib.Tactic
import Mathlib.Data.List.SplitBy

namespace Vincular

/-- The list of adjacent pairs `(w i, w (i+1))` of a word, from left to right. -/
def adj : List ℕ → List (ℕ × ℕ)
  | a :: c :: l => (a, c) :: adj (c :: l)
  | _ => []

@[simp] theorem adj_nil : adj [] = [] := rfl
@[simp] theorem adj_singleton (a : ℕ) : adj [a] = [] := rfl
@[simp] theorem adj_cons_cons (a c : ℕ) (l : List ℕ) : adj (a :: c :: l) = (a, c) :: adj (c :: l) :=
  rfl

theorem mem_of_mem_adj : ∀ {l : List ℕ} {e : ℕ × ℕ}, e ∈ adj l → e.1 ∈ l ∧ e.2 ∈ l
  | [], e, h => by simp at h
  | [a], e, h => by simp at h
  | a :: c :: l, e, h => by
    rw [adj_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := mem_of_mem_adj h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

theorem adj_append : ∀ {s t : List ℕ} (hs : s ≠ []) (ht : t ≠ []),
    adj (s ++ t) = adj s ++ (s.getLast hs, t.head ht) :: adj t
  | [], _, hs, _ => absurd rfl hs
  | [a], t, _, ht => by
    cases t with
    | nil => exact absurd rfl ht
    | cons b t => simp
  | a :: a' :: s, t, _, ht => by
    have ih := adj_append (s := a' :: s) (t := t) (by simp) ht
    simp only [List.cons_append, adj_cons_cons] at ih ⊢
    rw [ih]
    simp

theorem mem_adj_append_left {s t : List ℕ} {e : ℕ × ℕ} (h : e ∈ adj s) : e ∈ adj (s ++ t) := by
  by_cases ht : t = []
  · simpa [ht] using h
  · have hs : s ≠ [] := by rintro rfl; simp at h
    rw [adj_append hs ht]
    exact List.mem_append_left _ h

theorem mem_adj_append_right {s t : List ℕ} {e : ℕ × ℕ} (h : e ∈ adj t) : e ∈ adj (s ++ t) := by
  by_cases hs : s = []
  · simpa [hs] using h
  · have ht : t ≠ [] := by rintro rfl; simp at h
    rw [adj_append hs ht]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem mem_adj_flatten_of_mem {L : List (List ℕ)} {B : List ℕ} (hB : B ∈ L) {e : ℕ × ℕ}
    (h : e ∈ adj B) : e ∈ adj L.flatten := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hB
  simp only [List.flatten_append, List.flatten_cons]
  exact mem_adj_append_right (mem_adj_append_left h)

/-- A word is increasing. -/
def Inc (B : List ℕ) : Prop := B.IsChain (· < ·)

/-- No ascent at the junction of two consecutive nonempty lists. -/
def NoAscJunction (a b : List ℕ) : Prop := ∃ ha hb, ¬ a.getLast ha < b.head hb

theorem Inc.pairwise {B : List ℕ} (h : Inc B) : B.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.1 h

/-- In an increasing word, consecutive pairs are weakly ordered: earlier pair ends before the
later pair starts. -/
theorem Inc.adj_pairwise : ∀ {B : List ℕ}, Inc B → (adj B).Pairwise (fun e f => e.2 ≤ f.1)
  | [], _ => by simp
  | [a], _ => by simp
  | a :: c :: l, h => by
    have h' : Inc (c :: l) := List.IsChain.tail h
    rw [adj_cons_cons, List.pairwise_cons]
    refine ⟨fun f hf => ?_, Inc.adj_pairwise h'⟩
    have hf1 := (mem_of_mem_adj hf).1
    rcases List.mem_cons.1 hf1 with h1 | h1
    · exact h1.ge
    · exact (List.rel_of_pairwise_cons h'.pairwise h1).le

/-- An adjacent pair of a concatenation of blocks with no ascent at the junctions is an adjacent
pair of a block, or is not an ascent. -/
theorem mem_adj_flatten : ∀ {L : List (List ℕ)}, [] ∉ L → L.IsChain NoAscJunction →
    ∀ {f : ℕ × ℕ}, f ∈ adj L.flatten → (∃ B ∈ L, f ∈ adj B) ∨ f.2 ≤ f.1
  | [], _, _, f, hf => by simp at hf
  | [B], _, _, f, hf => by
    left
    exact ⟨B, by simp, by simpa using hf⟩
  | B :: B1 :: L, hn, hc, f, hf => by
    have hn' : [] ∉ B1 :: L := fun h => hn (List.mem_cons_of_mem _ h)
    have hB : B ≠ [] := fun h => hn (h ▸ List.mem_cons_self)
    have hB1 : B1 ≠ [] := fun h => hn' (h ▸ List.mem_cons_self)
    have hF : (B1 :: L).flatten ≠ [] := by simp [hB1]
    rw [List.isChain_cons_cons] at hc
    rw [List.flatten_cons, adj_append hB hF, List.mem_append, List.mem_cons] at hf
    rcases hf with hf | rfl | hf
    · exact Or.inl ⟨B, List.mem_cons_self, hf⟩
    · right
      obtain ⟨ha, hb, h⟩ := hc.1
      have : (B1 :: L).flatten.head hF = B1.head hb := by
        cases B1 with
        | nil => exact absurd rfl hB1
        | cons b B1 => simp
      simp only [this]
      exact not_lt.1 h
    · rcases mem_adj_flatten hn' hc.2 hf with ⟨B', hB', h⟩ | h
      · exact Or.inl ⟨B', List.mem_cons_of_mem _ hB', h⟩
      · exact Or.inr h

/-- The key translation: a pairwise condition `P` on the adjacent pairs of a word is equivalent to
the same condition between the adjacent pairs of distinct ascending runs, provided `P` holds
automatically when one of the pairs is not an ascent, or when the first pair ends weakly before the
second starts. -/
theorem pairwise_adj_flatten {P : ℕ × ℕ → ℕ × ℕ → Prop}
    (h1 : ∀ e f, e.2 ≤ e.1 → P e f) (h2 : ∀ e f, f.2 ≤ f.1 → P e f)
    (h3 : ∀ e f, e.2 ≤ f.1 → P e f) :
    ∀ {L : List (List ℕ)}, [] ∉ L → (∀ B ∈ L, Inc B) → L.IsChain NoAscJunction →
      ((adj L.flatten).Pairwise P ↔
        L.Pairwise (fun B B' => ∀ e ∈ adj B, ∀ f ∈ adj B', P e f))
  | [], _, _, _ => by simp
  | [B], _, hi, _ => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.pairwise_singleton,
      iff_true]
    exact (hi B List.mem_cons_self).adj_pairwise.imp (fun h => h3 _ _ h)
  | B :: B1 :: L, hn, hi, hc => by
    have hn' : [] ∉ B1 :: L := fun h => hn (List.mem_cons_of_mem _ h)
    have hB : B ≠ [] := fun h => hn (h ▸ List.mem_cons_self)
    have hB1 : B1 ≠ [] := fun h => hn' (h ▸ List.mem_cons_self)
    have hF : (B1 :: L).flatten ≠ [] := by simp [hB1]
    have hi' : ∀ B' ∈ B1 :: L, Inc B' := fun B' h => hi B' (List.mem_cons_of_mem _ h)
    have hc' := hc
    rw [List.isChain_cons_cons] at hc'
    have ih := pairwise_adj_flatten h1 h2 h3 hn' hi' hc'.2
    have hj : ((B1 :: L).flatten.head hF) ≤ B.getLast hB := by
      obtain ⟨ha, hb, h⟩ := hc'.1
      have : (B1 :: L).flatten.head hF = B1.head hb := by
        cases B1 with
        | nil => exact absurd rfl hB1
        | cons b B1 => simp
      rw [this]
      exact not_lt.1 h
    rw [List.flatten_cons, adj_append hB hF, List.pairwise_append, List.pairwise_cons,
      List.pairwise_cons (l := B1 :: L), ih]
    constructor
    · rintro ⟨-, ⟨-, hp⟩, hx⟩
      refine ⟨fun B' hB' e he f hf => ?_, hp⟩
      exact hx e he f (List.mem_cons_of_mem _ (mem_adj_flatten_of_mem hB' hf))
    · rintro ⟨hx, hp⟩
      refine ⟨(hi B List.mem_cons_self).adj_pairwise.imp (fun h => h3 _ _ h),
        ⟨fun f _ => h1 _ _ hj, hp⟩, fun e he f hf => ?_⟩
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h2 _ _ hj
      · rcases mem_adj_flatten hn' hc'.2 hf with ⟨B', hB', h⟩ | h
        · exact hx B' hB' e he f h
        · exact h2 _ _ h

end Vincular
