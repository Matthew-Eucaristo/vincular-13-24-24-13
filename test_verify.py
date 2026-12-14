import unittest
from itertools import permutations
import verify as v


class T(unittest.TestCase):
    def test_patterns_themselves(self):
        self.assertTrue(v.occ_direct((1, 3, 2, 4), "13-24"))
        self.assertFalse(v.occ_direct((1, 3, 2, 4), "24-13"))
        self.assertTrue(v.occ_direct((2, 4, 1, 3), "24-13"))
        self.assertFalse(v.occ_direct((2, 4, 1, 3), "13-24"))

    def test_adjacency_is_required(self):
        # 1 5 3 2 4: 1,3,2,4 is a classical 1324 but 1,3 are not adjacent; no vincular occurrence
        self.assertFalse(v.occ_direct((1, 5, 3, 2, 4), "13-24"))
        # the dash allows a gap between the two blocks
        self.assertTrue(v.occ_direct((1, 3, 5, 2, 4), "13-24"))
        self.assertTrue(v.occ_direct((2, 4, 5, 1, 3), "24-13"))

    def test_detectors_agree(self):
        for n in range(7):
            for p in permutations(range(1, n + 1)):
                for w in ("13-24", "24-13"):
                    self.assertEqual(v.occ_direct(p, w), v.occ_std(p, w))

    def test_counts(self):
        for n in range(8):
            ps = list(permutations(range(1, n + 1)))
            a = sum(not v.occ_direct(p, "13-24") for p in ps)
            b = sum(not v.occ_direct(p, "24-13") for p in ps)
            self.assertEqual((a, b), (v.KNOWN[n], v.KNOWN[n]))

    def test_n4_avoiders_differ_as_sets(self):
        ps = list(permutations(range(1, 5)))
        A = {p for p in ps if not v.occ_direct(p, "13-24")}
        B = {p for p in ps if not v.occ_direct(p, "24-13")}
        self.assertEqual(set(ps) - A, {(1, 3, 2, 4)})
        self.assertEqual(set(ps) - B, {(2, 4, 1, 3)})

    def test_runs(self):
        self.assertEqual(v.runs((2, 5, 1, 3, 4)), [(2, 5), (1, 3, 4)])
        self.assertEqual(v.runs(()), [])

    def test_proof_steps(self):
        for n in range(1, 6):
            self.assertTrue(v.check_proof_steps(n))

    def test_symmetries_do_not_explain_it(self):
        # reverse, complement and inverse do not map one avoider set onto the other at n = 4
        ps = list(permutations(range(1, 5)))
        A = {p for p in ps if not v.occ_direct(p, "13-24")}
        B = {p for p in ps if not v.occ_direct(p, "24-13")}
        rev = lambda p: p[::-1]
        comp = lambda p: tuple(5 - x for x in p)
        for f in (rev, comp, lambda p: rev(comp(p))):
            self.assertNotEqual({f(p) for p in A}, B)


if __name__ == "__main__":
    unittest.main()
