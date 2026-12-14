# Proof that 13-24 and 24-13 are Wilf-equivalent

## 1. Setting

All words are finite words of distinct positive integers. For a word w = w₁…w_m, its *arcs* are
the pairs (wᵢ, wᵢ₊₁), 1 ≤ i < m, ordered by i. For pairs e = (a, c) and f = (b, d) write

  e ⋉ f  ⟺  a < b < c < d.

If e ⋉ f then a < c and b < d, so both arcs are ascents, and c ≠ b, so the arcs are not
consecutive. Hence

* w avoids 13-24 ⟺ there are no arcs e before f in w with e ⋉ f;
* w avoids 24-13 ⟺ there are no arcs e before f in w with f ⋉ e.

A *block* is a nonempty increasing word. For blocks B, B′ write B ≪ B′ if every letter of B is
smaller than every letter of B′, i.e. max B < min B′. Write B → B′ ("B is compatible before B′")
if no arc e of B and arc f of B′ satisfy e ⋉ f.

**Lemma 1.** (a) Two arcs of the same block never satisfy ⋉ in either order.
(b) If B ≪ B′ then B → B′ and B′ → B.

*Proof.* (a) If e = (a, c) precedes f = (b, d) in an increasing word then c ≤ b, which
contradicts both a < b < c < d and b < a < d < c. (b) For arcs e = (a, c) of B and f = (b, d) of
B′ we have c < b, and the same contradiction applies. ∎

## 2. Block sequences

Fix n. A *block sequence* is a sequence L = (B₁, …, B_k) of blocks whose concatenation is a
permutation of {1, …, n}. Call L *forward* if B_x → B_y for all x < y, and *backward* if
B_y → B_x for all x < y. Call L *reduced* if there is no x with B_x ≪ B_{x+1}.

Since blocks are increasing, B_x ≪ B_{x+1} holds exactly when the last letter of B_x is smaller
than the first letter of B_{x+1}. So L is reduced exactly when its blocks are the maximal
ascending runs of its concatenation.

**Lemma 2.** The map sending a permutation to its sequence of maximal ascending runs is a
bijection from Av_n(13-24) onto the reduced forward block sequences, and from Av_n(24-13) onto
the reduced backward block sequences.

*Proof.* The map is a bijection from all permutations onto reduced block sequences, with inverse
concatenation. Let L be the run sequence of π. An arc of π lies inside a run or joins two
consecutive runs; the latter is a descent and is in no ⋉ relation. By Lemma 1(a), two arcs
inside the same run are in no ⋉ relation. Hence an occurrence of 13-24 in π is precisely a pair
of arcs e ∈ B_x, f ∈ B_y with x < y and e ⋉ f, that is, a failure of B_x → B_y. The case of 24-13
is identical with f ⋉ e. ∎

## 3. Inclusion–exclusion

A *segmentation* of a sequence L = (B₁, …, B_k) is a way to cut it into consecutive nonempty
segments. Call a segment (C₁, …, C_m) a *stack* if C₁ ≪ C₂ ≪ ⋯ ≪ C_m (adjacent pairs; this
implies C_x ≪ C_y for all x < y since blocks are nonempty).

**Lemma 3.** For every sequence of blocks L of length k,

  Σ_S (−1)^{k + |S|} = 1 if L is reduced, and 0 otherwise,

where S runs over the segmentations of L into stacks and |S| is the number of segments.

*Proof.* For k = 0 both sides are 1. Let k ≥ 1 and J = {x : B_x ≪ B_{x+1}}. A segmentation is
determined by the set T ⊆ {1, …, k−1} of junctions that are *not* cut, and its segments are
stacks exactly when T ⊆ J. It has k − |T| segments. So the sum is Σ_{T ⊆ J} (−1)^{|T|}, which is
1 if J = ∅ and 0 otherwise. ∎

A *segmented forward sequence* is a sequence S = (s₁, …, s_r) of nonempty stacks whose
concatenation s₁ ⋯ s_r is a forward block sequence; define *segmented backward sequences*
likewise. Put sgn(S) = (−1)^{k + r}, where k is the total number of blocks. Summing Lemma 3 over
all forward (respectively backward) block sequences and using Lemma 2:

  |Av_n(13-24)| = Σ_{S segmented forward} sgn(S),  |Av_n(24-13)| = Σ_{S segmented backward} sgn(S).  (★)

## 4. Reversing the segments

**Lemma 4.** S = (s₁, …, s_r) ↦ S^rev = (s_r, …, s₁) is a sign-preserving bijection between
segmented forward sequences and segmented backward sequences.

*Proof.* S^rev has the same stacks, hence the same blocks, the same k and r, and its
concatenation is still a permutation of {1, …, n}. It remains to see that the concatenation of
S^rev is backward. Take two blocks B before B′ in S^rev. If they lie in the same stack then
B ≪ B′, and B′ → B by Lemma 1(b). Otherwise they lie in different stacks, so B′ comes before B in
the concatenation of S, and B′ → B because S is forward. The same argument with the roles
exchanged shows that reversal maps segmented backward sequences to segmented forward ones, and
reversal is an involution. ∎

**Theorem.** |Av_n(13-24)| = |Av_n(24-13)| for all n ≥ 0.

*Proof.* Combine (★) with Lemma 4. ∎

## 5. Remarks

**Remark 1 (refinement).** Lemma 3 is applied to one block sequence L at a time, and reversal of
segments preserves the set of blocks. Restricting (★) to block sequences with a prescribed set of
blocks 𝔅 therefore gives: for every set partition 𝔅 of {1, …, n}, the number of permutations in
Av_n(13-24) whose set of maximal ascending runs is 𝔅 equals the corresponding number for
Av_n(24-13). In particular the two classes are equidistributed with respect to the number of
descents. This refinement is checked by brute force for n ≤ 9 but is not formalised in Lean.

**Remark 2 (scope of the argument).** The proof uses only that the forbidden configuration is a
relation between two ascents that fails whenever one ascent lies entirely weakly below the other.
In the Lean development this is the structure `Good`, and the steps are proved for any such
relation; the final theorem is stated only for 13-24 and 24-13.

**Remark 3 (not bijective).** The identity (★) has cancellation, so the argument does not give a
bijection Av_n(13-24) → Av_n(24-13).

## 6. Correspondence with the Lean development

| Here | Lean |
|---|---|
| arcs, ⋉ | `adj`, `LowCross` |
| → between blocks | `BlockRel` |
| ≪ | `Below` |
| forward / backward block sequences | `blockSeqs P n` |
| Lemma 1 | `Inc.adj_pairwise`, `blockRel_of_below` |
| Lemma 2 | `pairwise_adj_flatten`, `card_avoiders_eq` |
| Lemma 3 | `sum_splits_chain`, `card_eq_sum_sgn` |
| Lemma 4 | `reverse_mem_segSeqs`, `sgn_reverse`, `sum_sgn_swap` |
| Theorem | `card_avoids1324_eq_card_avoids2413` |
