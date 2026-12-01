"""Check joint inheritance moments, leaf-depth envelopes, and PDA addresses."""

from fractions import Fraction
from itertools import product
from math import comb, isclose, log2

from verify_pda_depth import depths, leaf_paths, shapes


HALF = Fraction(1, 2)
MARKS = (HALF, Fraction(1, 4))


def entropy(p):
    return -sum(float(x) * log2(x) for x in p if x)


def yule_moments(n):
    # Histories are equiprobable: choose one of k leaves and one of two marks.
    harmonic = sum(Fraction(1, k) for k in range(1, n))
    h_low = entropy((MARKS[1], 1 - MARKS[1]))
    mu, deviation = (1 + h_low) / 2, (1 - h_low) / 2
    sums = [Fraction(0) for _ in range(5)]
    count = 0

    def visit(leaves, centered_entropy):
        nonlocal count
        if len(leaves) == n:
            count += 1
            weighted_depth = sum(p * d for p, d in leaves)
            measured = entropy([p for p, d in leaves])
            assert isclose(measured, mu * float(weighted_depth) + deviation * float(centered_entropy), abs_tol=1e-12)
            x, y = weighted_depth - harmonic, centered_entropy
            for i, statistic in enumerate((x, y, x*x, y*y, x*y)):
                sums[i] += statistic
            return
        for i, (p, depth) in enumerate(leaves):
            rest = leaves[:i] + leaves[i+1:]
            for q, sign in zip(MARKS, (1, -1)):
                visit(rest + [(p*q, depth + 1), (p*(1-q), depth + 1)], centered_entropy + p*sign)

    visit([(Fraction(1), 0)], Fraction(0))
    a, energy = Fraction(7, 16), Fraction(1)
    depth_var = residual_var = Fraction(0)
    for k in range(1, n):
        residual_var += energy / k
        depth_var += energy / k - Fraction(1, k*k)
        energy *= 1 - a/k
    assert [t / count for t in sums] == [0, 0, depth_var, residual_var, 0]
    return count


def check_pda(n):
    trees = shapes(n)
    reach = {}
    marked_mean = Fraction(0)
    for tree in trees:
        paths = list(leaf_paths(tree))
        levels = sorted(depths(tree))
        for k, depth in enumerate(levels, 1):
            assert depth <= log2(n) + k - 1 + 1e-12
        # All addresses in a path to a leaf exist, including internal ones.
        addresses = {p[:j] for p in paths for j in range(len(p) + 1)}
        for addr in addresses:
            reach[addr] = reach.get(addr, 0) + 1
        # Q independent at different nodes gives path-wise product of means.
        mean_q = sum(MARKS) / len(MARKS)
        for path in paths:
            ones = sum(path)
            marked_mean += len(path) * mean_q**(len(path)-ones) * (1-mean_q)**ones

        # Heavy shallow leaves, a light residual group, and the width bound.
        k = n // 2
        p = [Fraction(3, 4*k)]*k + [Fraction(1, 4*(n-k))]*(n-k)
        width = max(sum(len(addr) == j for addr in addresses) for j in range(max(levels)+1))
        for cap in (1, 2, 3):
            b = sum(w for w in p if w <= Fraction(cap, n))
            assert sum(w*d for w, d in zip(p, levels)) >= n*b*b/(2*cap*width)
    assert marked_mean / len(trees) == Fraction(3*(n-1), n+1)
    for j in range(n):
        s = j + 1
        predicted = Fraction(s, 2*n-s) * comb(2*n-s, n)
        for addr in product((0, 1), repeat=j):
            assert reach.get(addr, 0) == predicted
    return len(trees)


if __name__ == "__main__":
    for n in (4, 5, 6):
        print(f"n={n}, {yule_moments(n)} Yule histories and exact joint moments passed.")
    count = sum(check_pda(n) for n in range(2, 10))
    print(f"{count} PDA trees: address counts, cascade mean, width bound and shallow ranks passed.")
