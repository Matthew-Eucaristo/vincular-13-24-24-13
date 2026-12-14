/-
Wilf-equivalence of the vincular patterns 13-24 and 24-13.
-/
import Vincular.Splits
import Vincular.Runs

namespace Vincular

open Classical

/-- `e = (a, c)` and `f = (b, d)` with `a < b < c < d`. -/
def LowCross (e f : ℕ × ℕ) : Prop := e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2

/-- The word `w` avoids the vincular pattern 13-24: there are no positions `i < j` with
`w i < w j < w (i+1) < w (j+1)`. (If `j = i + 1` the inequalities are contradictory, so the
requirement `i + 1 < j` of the pattern is automatic.) -/
def Avoids1324 (w : List ℕ) : Prop := (adj w).Pairwise (fun e f => ¬ LowCross e f)

/-- The word `w` avoids the vincular pattern 24-13: there are no positions `i < j` with
`w j < w i < w (j+1) < w (i+1)`. -/
def Avoids2413 (w : List ℕ) : Prop := (adj w).Pairwise (fun e f => ¬ LowCross f e)

/-- The permutations of `{0, …, n-1}`, as words. -/
def perms (n : ℕ) : Finset (List ℕ) := (List.range n).permutations.toFinset

theorem mem_perms {n : ℕ} {w : List ℕ} : w ∈ perms n ↔ w.Perm (List.range n) := by
  simp [perms]

/-- The hypotheses on a pairwise condition `P` on adjacent pairs that the argument needs. -/
structure Good (P : ℕ × ℕ → ℕ × ℕ → Prop) : Prop where
  h1 : ∀ e f, e.2 ≤ e.1 → P e f
  h2 : ∀ e f, f.2 ≤ f.1 → P e f
  h3 : ∀ e f, e.2 ≤ f.1 → P e f
  h4 : ∀ e f, f.2 ≤ e.1 → P e f

theorem Good.swap {P : ℕ × ℕ → ℕ × ℕ → Prop} (h : Good P) : Good (fun e f => P f e) :=
  ⟨fun e f he => h.h2 f e he, fun e f hf => h.h1 f e hf, fun e f he => h.h4 f e he,
    fun e f he => h.h3 f e he⟩

theorem good1324 : Good (fun e f => ¬ LowCross e f) := by
  constructor <;> (intro e f h hc; unfold LowCross at hc; omega)

/-- The condition `P` between adjacent pairs of two blocks. -/
def BlockRel (P : ℕ × ℕ → ℕ × ℕ → Prop) (B B' : List ℕ) : Prop :=
  ∀ e ∈ adj B, ∀ f ∈ adj B', P e f

/-- Sequences of nonempty increasing blocks whose concatenation is a permutation of
`{0, …, n-1}` and whose blocks pairwise satisfy `P` in the given order. -/
noncomputable def blockSeqs (P : ℕ × ℕ → ℕ × ℕ → Prop) (n : ℕ) : Finset (List (List ℕ)) :=
  (perms n).biUnion fun w =>
    (splits w).filter fun L => (∀ B ∈ L, Inc B) ∧ L.Pairwise (BlockRel P)

theorem mem_blockSeqs {P : ℕ × ℕ → ℕ × ℕ → Prop} {n : ℕ} {L : List (List ℕ)} :
    L ∈ blockSeqs P n ↔
      [] ∉ L ∧ L.flatten.Perm (List.range n) ∧ (∀ B ∈ L, Inc B) ∧ L.Pairwise (BlockRel P) := by
  simp only [blockSeqs, Finset.mem_biUnion, Finset.mem_filter, mem_splits, mem_perms]
  constructor
  · rintro ⟨w, hw, ⟨h1, rfl⟩, h2, h3⟩
    exact ⟨h1, hw, h2, h3⟩
  · rintro ⟨h1, hw, h2, h3⟩
    exact ⟨_, hw, ⟨h1, rfl⟩, h2, h3⟩

/-- Every element of `B` is smaller than every element of `B'`. -/
def Below (B B' : List ℕ) : Prop := ∀ x ∈ B, ∀ y ∈ B', x < y

theorem Inc.le_getLast : ∀ {B : List ℕ} (_ : Inc B) (hB : B ≠ []) {x : ℕ}, x ∈ B →
    x ≤ B.getLast hB
  | [], _, hB, _, _ => absurd rfl hB
  | [a], _, _, x, hx => by simp at hx; simp [hx]
  | a :: c :: l, h, _, x, hx => by
    have h' : Inc (c :: l) := List.IsChain.tail h
    have hac : a < c := (List.isChain_cons_cons.1 h).1
    rw [List.getLast_cons_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hac.le.trans (Inc.le_getLast h' (by simp) List.mem_cons_self)
    · exact Inc.le_getLast h' (by simp) hx

theorem Inc.head_le {B : List ℕ} (h : Inc B) (hB : B ≠ []) {x : ℕ} (hx : x ∈ B) :
    B.head hB ≤ x := by
  cases B with
  | nil => exact absurd rfl hB
  | cons b B =>
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · exact (List.rel_of_pairwise_cons h.pairwise hx).le

theorem not_below_iff {a b : List ℕ} (ha : a ≠ []) (hb : b ≠ []) (hia : Inc a) (hib : Inc b) :
    ¬ Below a b ↔ NoAscJunction a b := by
  constructor
  · intro h
    refine ⟨ha, hb, fun hlt => h fun x hx y hy => ?_⟩
    exact (hia.le_getLast ha hx).trans_lt (hlt.trans_le (hib.head_le hb hy))
  · rintro ⟨ha', hb', h⟩ hbel
    exact h (hbel _ (List.getLast_mem ha') _ (List.head_mem hb'))

theorem isChain_congr_mem {α : Type*} {R R' : α → α → Prop} : ∀ {l : List α},
    (∀ a ∈ l, ∀ b ∈ l, (R a b ↔ R' a b)) → (l.IsChain R ↔ l.IsChain R')
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons, List.isChain_cons_cons, h a (by simp) b (by simp),
      isChain_congr_mem (l := b :: l) fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]

theorem pairwise_below_of_isChain : ∀ {s : List (List ℕ)}, [] ∉ s → s.IsChain Below →
    s.Pairwise Below
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: s, hn, hc => by
    have hn' : [] ∉ b :: s := fun h => hn (List.mem_cons_of_mem _ h)
    rw [List.isChain_cons_cons] at hc
    have ih := pairwise_below_of_isChain hn' hc.2
    refine List.pairwise_cons.2 ⟨fun c hc' => ?_, ih⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact hc.1
    · have hb : b ≠ [] := fun h => hn' (h ▸ List.mem_cons_self)
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil b hb
      intro x hx y hy
      exact (hc.1 x hx z hz).trans (List.rel_of_pairwise_cons ih hc' z hz y hy)

theorem blockRel_of_below {P : ℕ × ℕ → ℕ × ℕ → Prop} (hP : Good P) {B B' : List ℕ}
    (h : Below B B') : BlockRel P B B' ∧ BlockRel P B' B := by
  constructor
  · intro e he f hf
    exact hP.h3 e f (h _ (mem_of_mem_adj he).2 _ (mem_of_mem_adj hf).1).le
  · intro f hf e he
    exact hP.h4 f e (h _ (mem_of_mem_adj he).2 _ (mem_of_mem_adj hf).1).le

/-! ### Step A: permutations and their ascending runs -/

theorem card_avoiders_eq {P : ℕ × ℕ → ℕ × ℕ → Prop} (hP : Good P) (n : ℕ) :
    ((perms n).filter fun w => (adj w).Pairwise P).card =
      ((blockSeqs P n).filter fun L => L.IsChain NoAscJunction).card := by
  refine Finset.card_nbij' (fun w => w.splitBy (fun x y => decide (x < y))) List.flatten
    ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hw ⊢
    have hn : [] ∉ w.splitBy (fun x y => decide (x < y)) := List.nil_notMem_splitBy _ _
    have hi : ∀ B ∈ w.splitBy (fun x y => decide (x < y)), Inc B := fun B hB => by
      simpa [Inc] using List.isChain_of_mem_splitBy hB
    have hc : (w.splitBy (fun x y => decide (x < y))).IsChain NoAscJunction :=
      (List.isChain_getLast_head_splitBy _ w).imp fun a b ⟨ha, hb, h⟩ =>
        ⟨ha, hb, by simpa using h⟩
    refine ⟨mem_blockSeqs.2 ⟨hn, ?_, hi, ?_⟩, hc⟩
    · rw [List.flatten_splitBy]; exact mem_perms.1 hw.1
    · have := (pairwise_adj_flatten hP.h1 hP.h2 hP.h3 hn hi hc).1
      rw [List.flatten_splitBy] at this
      exact this hw.2
  · intro L hL
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hL ⊢
    obtain ⟨hn, hp, hi, hr⟩ := mem_blockSeqs.1 hL.1
    exact ⟨mem_perms.2 hp, (pairwise_adj_flatten hP.h1 hP.h2 hP.h3 hn hi hL.2).2 hr⟩
  · intro w _
    exact List.flatten_splitBy _ w
  · intro L hL
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hL
    obtain ⟨hn, -, hi, -⟩ := mem_blockSeqs.1 hL.1
    refine List.splitBy_flatten hn (fun B hB => by simpa [Inc] using hi B hB) ?_
    exact hL.2.imp fun a b ⟨ha, hb, h⟩ => ⟨ha, hb, by simpa using h⟩

/-! ### Step B: inclusion–exclusion over junctions -/

/-- Segmented block sequences: lists of nonempty segments, each segment a chain of blocks
stacked entirely below one another, whose concatenation is a block sequence. -/
noncomputable def segSeqs (P : ℕ × ℕ → ℕ × ℕ → Prop) (n : ℕ) :
    Finset (List (List (List ℕ))) :=
  (blockSeqs P n).biUnion fun L => (splits L).filter fun S => ∀ s ∈ S, s.IsChain Below

theorem mem_segSeqs {P : ℕ × ℕ → ℕ × ℕ → Prop} {n : ℕ} {S : List (List (List ℕ))} :
    S ∈ segSeqs P n ↔ [] ∉ S ∧ (∀ s ∈ S, s.IsChain Below) ∧ S.flatten ∈ blockSeqs P n := by
  simp only [segSeqs, Finset.mem_biUnion, Finset.mem_filter, mem_splits]
  constructor
  · rintro ⟨L, hL, ⟨h1, rfl⟩, h2⟩
    exact ⟨h1, h2, hL⟩
  · rintro ⟨h1, h2, hL⟩
    exact ⟨_, hL, ⟨h1, rfl⟩, h2⟩

/-- The sign of a segmented block sequence. -/
def sgn (S : List (List (List ℕ))) : ℤ := (-1) ^ S.flatten.length * (-1) ^ S.length

theorem card_eq_sum_sgn (P : ℕ × ℕ → ℕ × ℕ → Prop) (n : ℕ) :
    (((blockSeqs P n).filter fun L => L.IsChain NoAscJunction).card : ℤ) =
      ∑ S ∈ segSeqs P n, sgn S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := List.flatten) (t := blockSeqs P n)
    (fun S hS => (mem_segSeqs.1 hS).2.2)]
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro L hL
  obtain ⟨hn, -, hi, -⟩ := mem_blockSeqs.1 hL
  have hfib : (segSeqs P n).filter (fun S => S.flatten = L) =
      (splits L).filter (fun S => ∀ s ∈ S, s.IsChain Below) := by
    ext S
    simp only [Finset.mem_filter, mem_segSeqs, mem_splits]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, rfl⟩
      exact ⟨⟨h1, rfl⟩, h2⟩
    · rintro ⟨⟨h1, rfl⟩, h2⟩
      exact ⟨⟨h1, h2, hL⟩, rfl⟩
  have hsum : ∑ S ∈ (splits L).filter (fun S => ∀ s ∈ S, s.IsChain Below), sgn S =
      (-1) ^ L.length *
        ∑ S ∈ (splits L).filter (fun S => ∀ s ∈ S, s.IsChain Below), (-1 : ℤ) ^ S.length := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [sgn, ((mem_splits _ _).1 (Finset.mem_filter.1 hS).1).2]
  have hch : L.IsChain (fun a b => ¬ Below a b) ↔ L.IsChain NoAscJunction :=
    isChain_congr_mem fun a ha b hb =>
      not_below_iff (fun h => hn (h ▸ ha)) (fun h => hn (h ▸ hb)) (hi a ha) (hi b hb)
  rw [hfib, hsum, sum_splits_chain Below L]
  by_cases h : L.IsChain NoAscJunction
  · rw [if_pos h, if_pos (hch.2 h), ← mul_pow]
    simp
  · rw [if_neg h, if_neg (fun h' => h (hch.1 h'))]
    simp

/-! ### Step C: reversing the order of the segments -/

theorem reverse_mem_segSeqs {P : ℕ × ℕ → ℕ × ℕ → Prop} (hP : Good P) {n : ℕ}
    {S : List (List (List ℕ))} (hS : S ∈ segSeqs P n) :
    S.reverse ∈ segSeqs (fun e f => P f e) n := by
  obtain ⟨h1, h2, h3⟩ := mem_segSeqs.1 hS
  obtain ⟨hn, hp, hi, hr⟩ := mem_blockSeqs.1 h3
  refine mem_segSeqs.2 ⟨by simpa using h1, fun s hs => h2 s (List.mem_reverse.1 hs), ?_⟩
  refine mem_blockSeqs.2 ⟨?_, ?_, ?_, ?_⟩
  · simpa [List.mem_flatten] using hn
  · exact ((List.reverse_perm S).flatten.flatten).trans hp
  · intro B hB
    apply hi
    simpa [List.mem_flatten] using hB
  · rw [List.pairwise_flatten] at hr ⊢
    refine ⟨fun s hs => ?_, ?_⟩
    · have hs' : s ∈ S := List.mem_reverse.1 hs
      have hns : [] ∉ s := fun h => hn (List.mem_flatten.2 ⟨s, hs', h⟩)
      exact (pairwise_below_of_isChain hns (h2 s hs')).imp
        fun h => (blockRel_of_below hP.swap h).1
    · rw [List.pairwise_reverse]
      exact hr.2.imp fun h B hB B' hB' e he f hf => h B' hB' B hB f hf e he

theorem sgn_reverse (S : List (List (List ℕ))) : sgn S.reverse = sgn S := by
  rw [sgn, sgn, List.length_reverse, ((List.reverse_perm S).flatten).length_eq]

theorem sum_sgn_swap {P : ℕ × ℕ → ℕ × ℕ → Prop} (hP : Good P) (n : ℕ) :
    ∑ S ∈ segSeqs P n, sgn S = ∑ S ∈ segSeqs (fun e f => P f e) n, sgn S :=
  Finset.sum_nbij' List.reverse List.reverse (fun _ h => reverse_mem_segSeqs hP h)
    (fun _ h => reverse_mem_segSeqs hP.swap h) (fun _ _ => List.reverse_reverse _)
    (fun _ _ => List.reverse_reverse _) (fun S _ => (sgn_reverse S).symm)

/-! ### The theorem -/

/-- **Wilf-equivalence of 13-24 and 24-13.** For every `n`, the number of permutations of
`{0, …, n-1}` avoiding the vincular pattern 13-24 equals the number avoiding 24-13. -/
theorem card_avoids1324_eq_card_avoids2413 (n : ℕ) :
    ((perms n).filter Avoids1324).card = ((perms n).filter Avoids2413).card := by
  have h1 : ((perms n).filter Avoids1324).card =
      ((blockSeqs (fun e f => ¬ LowCross e f) n).filter fun L => L.IsChain NoAscJunction).card := by
    convert card_avoiders_eq good1324 n using 3
    exact Iff.rfl
  have h2 : ((perms n).filter Avoids2413).card =
      ((blockSeqs (fun e f => ¬ LowCross f e) n).filter fun L => L.IsChain NoAscJunction).card := by
    convert card_avoiders_eq good1324.swap n using 3
    exact Iff.rfl
  have h3 := card_eq_sum_sgn (fun e f => ¬ LowCross e f) n
  have h4 := card_eq_sum_sgn (fun e f => ¬ LowCross f e) n
  have h5 := sum_sgn_swap good1324 n
  have : (((perms n).filter Avoids1324).card : ℤ) = ((perms n).filter Avoids2413).card := by
    rw [h1, h2, h3, h4, h5]
  exact_mod_cast this

end Vincular
