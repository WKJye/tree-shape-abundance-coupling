"""Exact Yule plane-tree probabilities and depth-tilt identities (standard library)."""

from fractions import Fraction
from functools import cache
from math import exp, isclose, log, pi, sqrt


@cache
def trees(leaves):
    if leaves == 1:
        return [(None, Fraction(1))]
    outcomes = []
    for left_size in range(1, leaves):
        for left, p_left in trees(left_size):
            for right, p_right in trees(leaves - left_size):
                outcomes.append(((left, right), p_left * p_right / (leaves - 1)))
    return outcomes


def depths(tree, depth=0):
    if tree is None:
        return [depth]
    return depths(tree[0], depth + 1) + depths(tree[1], depth + 1)


def node_entropy(tree, z, depth=0):
    """Compute subtree mass, J numerator and denominator at every split."""
    if tree is None:
        return z**depth, 0.0, Fraction(0)
    x, a_left, b_left = node_entropy(tree[0], z, depth + 1)
    y, a_right, b_right = node_entropy(tree[1], z, depth + 1)
    mass = x + y
    branch = -float(x) * log(x / mass, 2) - float(y) * log(y / mass, 2)
    return mass, a_left + a_right + branch, b_left + b_right + mass


def critical_root(lo, hi):
    def equation(z):
        return 2 * z * log(z) - 2 * z + 1

    assert equation(lo) * equation(hi) < 0
    for _ in range(60):
        mid = (lo + hi) / 2
        if equation(mid) * equation(lo) <= 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def check_critical_tree(levels, z, t):
    beta = log(z)
    drift = 2 * z - 1
    positions = [drift * t - beta * d for d in levels]
    masses = [exp(-v) for v in positions]
    additive = sum(masses)
    derivative = sum(v * w for v, w in zip(positions, masses))
    normalization = sum(z ** d for d in levels)
    probabilities = [z ** d / normalization for d in levels]
    entropy = -sum(p * log(p) for p in probabilities)
    depth = sum(p * d for p, d in zip(probabilities, levels))
    assert isclose(entropy, log(additive) + derivative / additive, abs_tol=1e-13)
    assert isclose(derivative / additive, drift * t - beta * depth, abs_tol=1e-13)
    ell = log(len(levels))
    assert isclose(entropy + beta * (depth - 2 * z * ell),
                   log(normalization) - drift * ell, abs_tol=1e-13)


def verify():
    parameters = [Fraction(x, 4) for x in (1, 2, 3, 4, 6, 9)]
    critical = (critical_root(0.1, 0.5), critical_root(1, 3))
    for z, estimate in zip(critical, (4.966490990, 0.668844592)):
        coefficient = abs(log(z)) * sqrt(pi / (4 * z)) / log(2)
        assert isclose(coefficient, estimate, abs_tol=1e-8)
    expected = {z: Fraction(1) for z in parameters}
    checked = 0
    for n in range(2, 9):
        outcomes = trees(n)
        assert sum(p for _, p in outcomes) == 1
        weighted = {z: Fraction() for z in parameters}
        for tree, probability in outcomes:
            levels = depths(tree)
            for z in critical:
                check_critical_tree(levels, z, 0.7 + log(n))
            trial_weights = [Fraction((i + 1) * d) for i, d in enumerate(levels)]
            trial_total = sum(trial_weights)
            trial = [float(w / trial_total) for w in trial_weights]
            trial_entropy = -sum(p * log(p) for p in trial)
            trial_depth = sum(p * d for p, d in zip(trial, levels))
            for width in (1, 2):
                buckets = {}
                for d, p in zip(levels, trial):
                    buckets.setdefault(d // width, []).append(p)
                masses = [sum(ps) for ps in buckets.values()]
                bucket_entropy = -sum(w * log(w) for w in masses)
                max_conditional = sum(sum(ps) * log(len(ps)) for ps in buckets.values())
                assert trial_entropy <= bucket_entropy + max_conditional + 5e-14
            scores = []
            for z in parameters:
                weights = [z**d for d in levels]
                partition = sum(weights)
                total_depth = sum(w * d for w, d in zip(weights, levels))
                next_sum = sum(partition + (2 * z - 1) * w for w in weights)
                assert next_sum / n == (1 + (2 * z - 1) / n) * partition
                weighted[z] += probability * partition
                subtree_mass, numerator, denominator = node_entropy(tree, z)
                assert partition == subtree_mass and denominator == total_depth
                score = numerator / float(denominator)
                mean = total_depth / partition
                profile_score = (log(partition) / float(mean) - log(z)) / log(2)
                assert isclose(score, profile_score, abs_tol=5e-14)
                gap = log(partition) - log(z) * trial_depth - trial_entropy
                divergence = sum(p * log(p / float(w / partition)) for p, w in zip(trial, weights))
                assert gap > -5e-14 and isclose(gap, divergence, abs_tol=5e-14)
                scores.append(score)
                if z == Fraction(1, 2):
                    assert partition == 1 and isclose(score, 1, abs_tol=5e-14)
            if min(levels) != max(levels):
                assert scores[0] < scores[1] and all(a > b for a, b in zip(scores[1:], scores[2:]))
            else:
                assert all(isclose(x, 1, abs_tol=5e-14) for x in scores)
            checked += 1
        for z in parameters:
            expected[z] *= 1 + (2 * z - 1) / (n - 1)
            assert weighted[z] == expected[z]
    print(f"{checked} plane trees across n=2..8, {len(parameters)} depth tilts each.")
    print("Exact profile expectation, split drift and Kraft identity verified.")
    print("Node-by-node J, Gibbs identity and treewise monotonicity agree.")
    print("The entropy envelope gap equals the KL divergence for every test tree.")
    print("Two depth partitions give the asserted conditional-entropy upper bound.")
    print(f"Verified both critical coefficients and {2 * checked} martingale/entropy identities.")


if __name__ == "__main__":
    verify()
