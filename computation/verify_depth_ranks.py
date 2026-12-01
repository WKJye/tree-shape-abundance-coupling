"""Exact checks of finite PDA identities using ordered Catalan trees."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, cosh, exp, expm1, isclose, log1p, sqrt


def catalan(leaves):
    return comb(2 * leaves - 2, leaves - 1) // leaves


@cache
def trees(n):
    if n == 1:
        return (None,)
    return tuple((left, right) for i in range(1, n)
                 for left in trees(i) for right in trees(n - i))


def leaf_paths(tree, path=()):
    if tree is None:
        yield path
    else:
        for direction, child in enumerate(tree):
            yield from leaf_paths(child, path + (direction,))


@cache
def shallow_counts(n, depth):
    """Count trees by the number of original leaves at depth <= depth."""
    if depth < 0:
        return Counter({0: catalan(n)})
    if n == 1:
        return Counter({1: 1})
    result = Counter()
    for i in range(1, n):
        for l, ways_l in shallow_counts(i, depth - 1).items():
            for r, ways_r in shallow_counts(n - i, depth - 1).items():
                result[l + r] += ways_l * ways_r
    return result


def forest_count(n, roots):
    if roots > n:
        return 0
    return roots * comb(2 * n - roots, n) // (2 * n - roots)


def hypergeometric_cdf_count(n, m, rank, depth):
    """Sum over trees and subsets for depth of the rank-th candidate <= depth."""
    result = 0
    for shallow, ways in shallow_counts(n, depth).items():
        for seen in range(rank, min(m, shallow) + 1):
            if m - seen <= n - shallow:
                result += ways * comb(shallow, seen) * comb(n - shallow, m - seen)
    return result


@cache
def cut_law(height):
    """Unconditioned GW joint law of leaves below the cut and frontier size."""
    if height == 0:
        return Counter({(0, 1): Fraction(1)})
    result = Counter({(1, 0): Fraction(1, 2)})
    for (f, b), p in cut_law(height - 1).items():
        for (g, c), q in cut_law(height - 1).items():
            result[f + g, b + c] += p * q / 2
    return result


def check_spine():
    comparisons = 0
    for h in range(5):
        law = cut_law(h)
        assert sum(law.values()) == 1
        assert sum(b * prob for (f, b), prob in law.items()) == 1
        for theta in (Fraction(1, 20), Fraction(1, 2), Fraction(1)):
            result = v = Fraction(1)
            for _ in range(h):
                result *= v
                v = (1 - theta + v * v) / 2
            assert result == sum(b * prob * (1 - theta) ** f for (f, b), prob in law.items())
        for n in range(3, 11):
            q_n = Fraction(2 * catalan(n), 4 ** n)
            for m in (1, n // 2, n):
                survival = Fraction(0)
                normalization = Fraction(0)
                for (f, b), prob in law.items():
                    s = n - f
                    if not b:
                        forest_prob = int(s == 0)
                    elif s >= b:
                        forest_prob = Fraction(2 ** b * forest_count(s, b), 4 ** s)
                    else:
                        continue
                    mass = prob * forest_prob / q_n
                    normalization += mass
                    if s >= m:
                        survival += mass * Fraction(comb(s, m), comb(n, m))
                total = catalan(n) * comb(n, m)
                exact = 1 - Fraction(hypergeometric_cdf_count(n, m, 1, h - 1), total)
                assert normalization == 1 and survival == exact
                comparisons += 1
    print(f"Cut/mark identities checked for {comparisons} (h,n,m) combinations.")

    # Binomial thinning of the candidate set gives the generating function
    # of the number of shallow candidates at arbitrary finite n.
    for n in range(4, 9):
        m, h, z = 3, 3, Fraction(2, 5)
        shallow_pgf = Fraction(1)
        for k in range(1, m + 1):
            prob = Fraction(hypergeometric_cdf_count(n, m, k, h - 1), catalan(n) * comb(n, m))
            shallow_pgf += (z ** k - z ** (k - 1)) * prob
        mixture = Fraction(0)
        for j in range(m + 1):
            empty = 1 - Fraction(hypergeometric_cdf_count(n, j, 1, h - 1), catalan(n) * comb(n, j))
            mixture += comb(m, j) * (1 - z) ** j * z ** (m - j) * empty
        assert shallow_pgf == mixture

    # The root recursion is exact; compare the resulting Riemann sum to
    # the closed form at a vanishing marking probability on three scales.
    for t in (0.5, 1.0, 2.0):
        mesh = 1 / 4096
        eta = mesh * mesh
        a = sqrt(-expm1(-eta))
        u = log_survival = 0.0
        for _ in range(round(t / mesh)):
            log_survival += log1p(-u)
            u += (a * a - u * u) / 2
        target = 1 / cosh(t / 2) ** 2
        assert isclose(exp(log_survival), target, abs_tol=0.0002)
        print(f"t={t:g}: discrete spine {exp(log_survival):.7f}, sech^2(t/2) {target:.7f}")


def check():
    profiles = ranks = pairs = 0
    for n in range(2, 9):
        m = min(n, 3)
        rank_hist = [Counter() for _ in range(m)]
        minimum = Counter()
        for tree in trees(n):
            paths = list(leaf_paths(tree))
            depths = [len(p) for p in paths]
            minimum[min(depths)] += 1
            epsilon = Fraction(1, n * n)
            # The light leaves are all except one chosen shallowest leaf.
            chosen = depths.index(min(depths))
            direct = (1 - epsilon) * depths[chosen] + epsilon * (sum(depths) - depths[chosen]) / (n - 1)
            assert direct == (1 - n * epsilon / (n - 1)) * min(depths) + epsilon * sum(depths) / (n - 1)
            for indexes in combinations(range(n), m):
                ordered = sorted((depths[i], i) for i in indexes)
                for b, (d, _) in enumerate(ordered, 1):
                    rank_hist[b - 1][d] += 1
                    # Compare the best b-subset sum to a directly sorted score.
                    # Weights are increasing by rank, not uniform.
                    coeff = list(range(1, b + 1))
                    target = sum(w * dep for w, (dep, _) in zip(coeff, ordered))
                    optimum = min(sum(w * dep for w, dep in zip(coeff, sorted(sub)))
                                  for sub in combinations((depths[i] for i in indexes), b))
                    assert target == optimum
                    selected = ordered[:b]
                    edges = {paths[i][:j] for _, i in selected for j in range(1, depths[i] + 1)}
                    assert d <= len(edges) <= b * d
                    pairs += 1
        assert sum(minimum.values()) == catalan(n)
        for depth in range(n + 1):
            assert sum(v for d, v in minimum.items() if d >= depth) == forest_count(n, 2 ** depth)
            profiles += 1
            for b in range(1, m + 1):
                assert sum(v for d, v in rank_hist[b - 1].items() if d <= depth) == hypergeometric_cdf_count(n, m, b, depth)
                ranks += 1
    print(f"Exact rank CDFs: {ranks}; forest counts: {profiles}; marked rank/subset checks: {pairs}.")
    n = 1000
    for h in (1, 2, 3, 4):
        a = 2 ** h
        finite = Fraction(forest_count(n, a), catalan(n))
        limit = Fraction(a, 2 ** (a - 1))
        print(f"h={h}, P(M_{n} >= h)={float(finite):.9f}, limit={float(limit):.9f}")
    check_spine()


if __name__ == "__main__":
    check()
