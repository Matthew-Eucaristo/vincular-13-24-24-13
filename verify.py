#!/usr/bin/env python3
"""Exact brute-force checks for the Wilf-equivalence 13-24 == 24-13 (standard library only).

Conventions (arXiv:2612.16039, Section 1): letters not separated by a dash must be adjacent
in the permutation.  With positions i < i+1 < j < j+1:
    13-24 :  p[i] < p[j] < p[i+1] < p[j+1]
    24-13 :  p[j] < p[i] < p[j+1] < p[i+1]

Checks performed for every n <= N:
  (C1) two independent detectors agree on every permutation;
  (C2) |Av_n(13-24)| = |Av_n(24-13)|, and the counts match the known initial terms;
  (C3) the refinement: equality for every fixed set of ascending runs;
  (C4) (n <= M) every step of the proof: run decomposition, the signed-sum identity, and
       the segment-reversal involution.
"""
import sys
from itertools import permutations
from collections import Counter

KNOWN = [1, 1, 2, 6, 23, 105, 550, 3231, 20960, 148460, 1138127, 9377296]


def occ_direct(p, which):
    """Detector 1: straight from the positional definition."""
    n = len(p)
    for i in range(n - 3):
        for j in range(i + 2, n - 1):
            if which == "13-24" and p[i] < p[j] < p[i + 1] < p[j + 1]:
                return True
            if which == "24-13" and p[j] < p[i] < p[j + 1] < p[i + 1]:
                return True
    return False


def std(seq):
    """Standardisation of a sequence of distinct numbers to a word on 1..k."""
    order = sorted(seq)
    return tuple(order.index(x) + 1 for x in seq)


def occ_std(p, which):
    """Detector 2: standardise the four chosen entries and compare with the pattern."""
    target = {"13-24": (1, 3, 2, 4), "24-13": (2, 4, 1, 3)}[which]
    n = len(p)
    return any(std((p[i], p[i + 1], p[j], p[j + 1])) == target
               for i in range(n - 1) for j in range(i + 2, n - 1))


def runs(p):
    """Maximal ascending runs of p, left to right."""
    r = [[p[0]]] if p else []
    for a, b in zip(p, p[1:]):
        if a < b:
            r[-1].append(b)
        else:
            r.append([b])
    return [tuple(x) for x in r]


def arcs(block):
    return list(zip(block, block[1:]))


def low_cross(e, f):
    return e[0] < f[0] < e[1] < f[1]


def below(a, b):
    return max(a) < min(b)


def compositions(n):
    """All ways to cut range(n) into consecutive nonempty intervals."""
    for mask in range(1 << max(n - 1, 0)):
        cuts = [0] + [k + 1 for k in range(n - 1) if mask >> k & 1] + [n]
        yield [(cuts[t], cuts[t + 1]) for t in range(len(cuts) - 1)]


def ok_blocks(L, which):
    """Pairwise condition on a sequence of blocks: no crossing in the forbidden orientation."""
    for x in range(len(L)):
        for y in range(x + 1, len(L)):
            for e in arcs(L[x]):
                for f in arcs(L[y]):
                    bad = low_cross(e, f) if which == "13-24" else low_cross(f, e)
                    if bad:
                        return False
    return True


def check_proof_steps(n):
    """(C4) Check each step of the proof on all permutations of size n."""
    perms = list(permutations(range(1, n + 1)))
    for which, other in (("13-24", "24-13"), ("24-13", "13-24")):
        # Step A: avoidance is the pairwise block condition on the ascending runs.
        for p in perms:
            assert (not occ_direct(p, which)) == ok_blocks(runs(p), which), (p, which)
        # Block sequences: any cutting of a permutation into increasing blocks, with the
        # pairwise condition.  Step B: signed sum over segmentations = number of avoiders.
        seg = set()
        for p in perms:
            for comp in compositions(n):
                L = [p[a:b] for a, b in comp]
                if any(list(B) != sorted(B) for B in L) or not ok_blocks(L, which):
                    continue
                for comp2 in compositions(len(L)):
                    S = tuple(tuple(L[a:b]) for a, b in comp2)
                    if all(below(s[t], s[t + 1]) for s in S for t in range(len(s) - 1)):
                        seg.add(S)
        total = sum((-1) ** (sum(len(s) for s in S) + len(S)) for S in seg)
        assert total == sum(not occ_direct(p, which) for p in perms), (n, which, total)
        # Step C: reversing the order of segments maps into the other family.
        for S in seg:
            L = [B for s in reversed(S) for B in s]
            assert ok_blocks(L, other), (S, which)
    return True


def main(N=8, M=6):
    for n in range(0, N + 1):
        A = Counter()
        B = Counter()
        for p in permutations(range(1, n + 1)):
            a = occ_direct(p, "13-24")
            b = occ_direct(p, "24-13")
            assert a == occ_std(p, "13-24") and b == occ_std(p, "24-13"), p   # (C1)
            key = frozenset(runs(p))
            if not a:
                A[key] += 1
            if not b:
                B[key] += 1
        ca, cb = sum(A.values()), sum(B.values())
        assert ca == cb == KNOWN[n], (n, ca, cb)                               # (C2)
        assert A == B, n                                                        # (C3)
        steps = check_proof_steps(n) if 1 <= n <= M else None                  # (C4)
        print(f"n={n}: |Av(13-24)|={ca} |Av(24-13)|={cb} run-set classes={len(A)} "
              f"refined equal=True proof steps={'checked' if steps else 'skipped'}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:]]
    main(*args)
