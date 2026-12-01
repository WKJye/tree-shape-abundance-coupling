"""Compare the Caraceni--Curien--Stephenson kernel with exact profile differences."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb

from verify_depth_ranks import catalan, leaf_paths, trees


@cache
def leaves(tree):
    return 1 if tree is None else leaves(tree[0]) + leaves(tree[1])


@cache
def growth(tree):
    if tree is None:
        return Counter({0: Fraction(1)})
    left, right = tree
    a, b = leaves(left) - 1, leaves(right) - 1
    c = Fraction((a + 1) * (2 * a + 1) * (a + 3 * b + 3),
                 (a + b + 1) * (a + b + 2) * (2 * (a + b) + 3))
    law = Counter()
    for branch, probability in ((left, c), (right, 1 - c)):
        for depth, mass in growth(branch).items():
            law[depth + 1] += probability * mass
    return law


def split_probabilities(n_max):
    for n in range(2, n_max + 1):
        for i in range(1, n):
            j = n - i
            a, b = i - 1, j - 1
            c = Fraction((a + 1) * (2 * a + 1) * (a + 3 * b + 3),
                         (a + b + 1) * (a + b + 2) * (2 * (a + b) + 3))
            gap = Fraction(i * j * ((4 * i - 3) * n + 1),
                           (n - 1) * n ** 2 * (2 * n - 1))
            assert c - Fraction(i, n) ** 2 == gap > 0


def check_core_lengths():
    marked_count = 0
    for n in range(4, 9):
        for k in (3, 4):
            counts = Counter()
            for tree in trees(n):
                paths = tuple(leaf_paths(tree))
                clades = Counter(path[:i] for path in paths for i in range(1, len(path) + 1))
                law = growth(tree)
                weighted_depth = sum(d * p for d, p in law.items())
                assert weighted_depth >= sum(Fraction(m, n) ** 2 for m in clades.values())
                for sample in combinations(paths, k):
                    edges = Counter(path[:i] for path in sample for i in range(1, len(path) + 1))
                    j = len(edges) - (2 * k - 2)
                    core = sum(m >= 2 for m in edges.values())
                    u = core - (k - 2)
                    assert 0 <= u <= j
                    counts[j, u] += 1
                    for b in range(2, k + 1):
                        root_splits = (0,) in edges and (1,) in edges
                        slots = int(root_splits) + sum(
                            m >= b and prefix + (0,) in edges and prefix + (1,) in edges
                            for prefix, m in edges.items()
                        )
                        assert slots >= (k + b - 2) // (b - 1) - 1
                        core_b = sum(m >= b for m in edges.values())
                        shared_paths = sum(comb(m, b) for m in edges.values() if m >= b)
                        assert shared_paths >= core_b >= slots - 1
                    marked_count += 1
            for j in {j for j, u in counts}:
                total = sum(counts[j, u] for u in range(j + 1))
                for u in range(j + 1):
                    target = Fraction(comb(u + k - 2, k - 2) * comb(j - u + k - 1, k - 1),
                                      comb(j + 2 * k - 2, 2 * k - 2))
                    assert Fraction(counts[j, u], total) == target
    return marked_count


def profile(n, d):
    if d < 1 or d >= n:
        return Fraction(0)
    m = n - 1
    return Fraction(2 ** d * d * comb(2 * m - d, m),
                    (2 * m - d) * catalan(n))


def check():
    trials = 0
    for n in range(2, 11):
        direct = Counter()
        for tree in trees(n):
            direct.update(growth(tree))
            trials += 1
        assert sum(direct.values()) == catalan(n)
        p_next = Fraction(0)
        for d in reversed(range(n)):
            delta = profile(n + 1, d + 1) - profile(n, d + 1)
            p_next = (p_next + delta) / 2
            assert direct[d] / catalan(n) == p_next
        expected = sum(d * mass for d, mass in direct.items()) / catalan(n)
        kernel = Fraction(4 ** (n - 1), comb(2 * n - 2, n - 1))
        assert expected == Fraction(3 * n, 2 * n - 1) * kernel - 3
    print(f"Checked exact growth-depth PMFs and means on {trials} plane trees, 2 to 10 leaves.")
    split_probabilities(100)
    print(f"Checked clade mass inequality and core-slot lengths on {check_core_lengths()} marked trees.")


if __name__ == "__main__":
    check()
