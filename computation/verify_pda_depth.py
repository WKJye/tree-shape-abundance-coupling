"""Enumerate planar PDA trees, independently checking depth-profile formulas."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, exp, isclose, log, sqrt


@lru_cache(maxsize=None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple(
        (left, right)
        for split in range(1, n)
        for left in shapes(split)
        for right in shapes(n - split)
    )


def depths(tree, level=0):
    if tree is None:
        yield level
    else:
        for child in tree:
            yield from depths(child, level + 1)


def branch_score(tree, weights):
    if tree is None:
        return next(weights), 0., 0.
    s1, a1, b1 = branch_score(tree[0], weights)
    s2, a2, b2 = branch_score(tree[1], weights)
    total = s1 + s2
    gain = (s1 * log(total / s1) + s2 * log(total / s2)) / log(2)
    return total, a1 + a2 + gain, b1 + b2 + total


def score_by_profile(levels, weights):
    norm = sum(weights)
    p = [w / norm for w in weights]
    entropy = -sum(x * log(x) for x in p)
    mean = sum(x * d for x, d in zip(p, levels))
    return entropy / (log(2) * mean), mean, entropy


def leaf_paths(tree, prefix=()):
    if tree is None:
        yield prefix
    else:
        for direction, subtree in enumerate(tree):
            yield from leaf_paths(subtree, prefix + (direction,))


def replace(tree, path, new_tree):
    if not path:
        return new_tree
    branches = list(tree)
    branches[path[0]] = replace(branches[path[0]], path[1:], new_tree)
    return tuple(branches)


def check_grafts():
    checked = 0
    for n in range(2, 7):
        for r in range(2, 6):
            for k in range(3):
                outputs = set()
                grafts = [g for g in shapes(r) if max(depths(g)) > k]
                for tree in shapes(n):
                    paths = list(leaf_paths(tree))
                    height = max(map(len, paths))
                    for path in paths:
                        if height - len(path) > k:
                            continue
                        for g in grafts:
                            expanded = replace(tree, path, g)
                            assert expanded not in outputs
                            outputs.add(expanded)
                            checked += 1
                assert len(outputs) <= len(shapes(n + r - 1))
    return checked


def check(n):
    profiles = Counter()
    b2_sum = 0
    for tree in shapes(n):
        levels = list(depths(tree))
        profiles.update(levels)
        fair = [Fraction(1, 2**d) for d in levels]
        assert sum(fair) == 1
        b2_sum += sum(w * d for w, d in zip(fair, levels))
        scores = []
        for z in (.3, .4, .5, .8, 1., 1.6):
            weights = [z**d for d in levels]
            j, mean, entropy = score_by_profile(levels, weights)
            _, a, b = branch_score(tree, iter(weights))
            assert isclose(j, a / b, abs_tol=2e-13)
            assert isclose(entropy, log(sum(weights)) - mean * log(z), abs_tol=2e-13)
            scores.append(j)
        assert isclose(scores[2], 1, abs_tol=2e-13)
        if min(levels) < max(levels):
            assert scores[0] < scores[1] < scores[2]
            assert scores[2] > scores[3] > scores[4] > scores[5]
        for beta in (-1.1, 0., .8):
            marks = [1 + i % 3 for i in range(n)]
            weights = [w * exp(beta * d / sqrt(n)) for w, d in zip(marks, levels)]
            _, mean, entropy = score_by_profile(levels, weights)
            expected_log_mark = sum(x * log(w) for x, w in zip(weights, marks)) / sum(weights)
            deficit = beta * mean / sqrt(n) + expected_log_mark - log(sum(weights) / n)
            assert isclose(log(n) - entropy, deficit, abs_tol=2e-13)
    nt = len(shapes(n))
    m = n - 1
    assert nt == comb(2*m, m) // n
    assert b2_sum / nt == Fraction(3 * (n - 1), n + 1)
    for j in range(1, n):
        expected = Fraction(n * j * 2**j * comb(2*m-j, m), (2*m-j) * comb(2*m, m))
        assert Fraction(profiles[j], nt) == expected
        assert expected <= 2 * j
    return nt


if __name__ == "__main__":
    checked = sum(check(n) for n in range(2, 10))
    print(f"{checked} plane trees (2–9 leaves): depth counts, B2 means,")
    print("nodewise/entropy scoring, monotonicity and marked entropy identities verified.")
    print(f"{check_grafts()} near-top grafts produced distinct trees within each parameter group.")
