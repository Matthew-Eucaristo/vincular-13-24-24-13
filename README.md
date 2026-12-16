> **Moved.** This artifact is now maintained in [`Matthew-Eucaristo/math-problems`](https://github.com/Matthew-Eucaristo/math-problems/tree/main/problems/vincular-13-24-24-13). This repository is retained as a read-only historical snapshot; corrections, verification updates, issues, and pull requests should use the consolidated repository.

# Wilf-equivalence of the vincular patterns 13-24 and 24-13

**Theorem.** For every n ≥ 0, the number of permutations of {1, …, n} avoiding the vincular
pattern 13-24 equals the number avoiding 24-13.

This is part (2) of the conjecture in Section 6.2 ("Other Wilf-equivalences") of

> N. Beaton and N. Britt, *23-1-4 avoiding permutations and the powered Catalan numbers*,
> arXiv:2612.16039,

where the two sequences are observed to agree (1, 2, 6, 23, 105, 550, 3231, 20960, …).

## Definitions

Following Section 1.1 of the paper, letters of a pattern not separated by a dash must be adjacent
in the permutation. For a permutation π = π₁…πₙ:

* π contains **13-24** if there are i, j with i + 1 < j and π_i < π_j < π_{i+1} < π_{j+1};
* π contains **24-13** if there are i, j with i + 1 < j and π_j < π_i < π_{j+1} < π_{i+1}.

## Status of each claim

| Claim | Evidence |
|---|---|
| Av_n(13-24) and Av_n(24-13) are equinumerous for all n | written proof (`PROOF.md`); Lean 4 proof, `Vincular.card_avoids1324_eq_card_avoids2413` |
| The Lean predicates are the positional definitions above | Lean, `avoids1324_iff`, `avoids2413_iff`, `card_perms` |
| Counts for n ≤ 11: 1, 2, 6, 23, 105, 550, 3231, 20960, 148460, 1138127, 9377296 | brute force only: `verify.py` (n ≤ 9), `bf.c` (n ≤ 11) |
| Refinement: equality for each fixed set of ascending runs | written proof (Remark 1 of `PROOF.md`); brute force n ≤ 9; **not** in Lean |
| Each step of the proof on all permutations of size ≤ 6 | `verify.py` check (C4) |

What is **not** claimed:

* No explicit bijection is constructed. The proof is an inclusion–exclusion identity followed by
  a sign-preserving involution on signed objects; it yields equinumerosity only.
* No closed form, generating function or succession rule for the sequence is given.
* Part (1) of the same conjecture is not addressed.
* We did not search the literature beyond the cited paper, which states that it is not aware
  of this equivalence having been conjectured before; we make no novelty claim.

## Proof idea

Cut a permutation into its maximal ascending runs. An occurrence of either pattern is a pair of
"crossing" ascents a < b < c < d, (a,c) and (b,d), which must lie in two different runs; the
pattern is 13-24 if the run holding (a,c) comes first and 24-13 otherwise. Permutations are
sequences of runs with no adjacent pair B, B' such that max B < min B'. Inclusion–exclusion over
such adjacent pairs rewrites the number of avoiders as a signed sum over sequences of blocks cut
into segments, each segment a chain of blocks stacked entirely below one another. Blocks in one
segment never cross, so reversing the order of the segments exchanges the two avoidance
conditions and preserves the sign. Details: `PROOF.md`.

## Reproducing

Python ≥ 3.8, standard library only:

```
python3 verify.py 9 6            # ~15 s; ends with ALL CHECKS PASSED
python3 -m unittest test_verify  # 8 tests
gcc -O2 -o bf bf.c && ./bf 11    # independent C count, ~1 min
```

Lean 4 (toolchain `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`):

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the axioms of the main theorem and of the specification lemmas; each is
`[propext, Classical.choice, Quot.sound]`. The sources contain no `sorry`, `admit`,
`native_decide`, `unsafe` or `axiom`.

## Files

| File | Content |
|---|---|
| `PROOF.md` | the proof |
| `verify.py`, `test_verify.py` | exact brute-force verifier and tests |
| `bf.c` | independent C enumeration |
| `lean/Vincular/Splits.lean` | segmentations of a list; the inclusion–exclusion identity |
| `lean/Vincular/Runs.lean` | adjacent pairs and ascending runs |
| `lean/Vincular/Main.lean` | definitions and the main theorem |
| `lean/Vincular/Spec.lean` | positional form of the definitions; `card_perms` |

## Formal statement

```lean
def LowCross (e f : ℕ × ℕ) : Prop := e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2
def Avoids1324 (w : List ℕ) : Prop := (adj w).Pairwise (fun e f => ¬ LowCross e f)
def Avoids2413 (w : List ℕ) : Prop := (adj w).Pairwise (fun e f => ¬ LowCross f e)
def perms (n : ℕ) : Finset (List ℕ) := (List.range n).permutations.toFinset

theorem card_avoids1324_eq_card_avoids2413 (n : ℕ) :
    ((perms n).filter Avoids1324).card = ((perms n).filter Avoids2413).card
```

Here `adj w` is the list of adjacent pairs (wᵢ, wᵢ₊₁), and permutations are words on
{0, …, n−1}. `avoids1324_iff` and `avoids2413_iff` restate the predicates with explicit positions.
