"""Check the exact top-window surgery on Catalan trees and the limiting PGF."""

from collections import Counter, defaultdict
from functools import cache
from math import log

from verify_depth_ranks import trees


@cache
def depth_profile(tree):
    """Numbers of leaves at depth zero, one, and so on."""
    if tree is None:
        return (1,)
    left, right = map(depth_profile, tree)
    layers = Counter(dict(enumerate(left)))
    layers.update(dict(enumerate(right)))
    return (0,) + tuple(layers[j] for j in range(max(len(left), len(right))))


def bounded_forests(r, max_n):
    """Multiply independent one-tree counts, keeping height strictly below or at r."""
    one = Counter()
    for n in range(1, min(2**r, max_n) + 1):
        for tree in trees(n):
            profile = depth_profile(tree)
            if len(profile) <= r + 1:
                counts = profile + (0,) * (r + 1 - len(profile))
                one[counts[::-1]] += 1
    rows = [Counter({(0,) * (r + 1): 1})]
    for _ in range(max_n):
        counts = Counter()
        for first, ways in rows[-1].items():
            for second, ways_one in one.items():
                combined = tuple(a + b for a, b in zip(first, second))
                if sum(combined) <= max_n:
                    counts[combined] += ways * ways_one
        rows.append(counts)
    return rows


def check_surgery(max_n=10):
    total_trees = 0
    trunks = Counter()
    direct = defaultdict(Counter)
    entropy_tests = 0
    for n in range(2, max_n + 1):
        for tree in trees(n):
            total_trees += 1
            depths = depth_profile(tree)
            h = len(depths) - 1
            counts = depths[::-1]
            trunks[n, h, counts[0]] += 1
            for r in range(min(h, 4)):
                direct[r][n, h, counts[:r + 1]] += 1
            for z in (1.25, 2.0, 4.0):
                u = sum(count * z**-j for j, count in enumerate(counts))
                v = sum(j * count * z**-j for j, count in enumerate(counts))
                log_z = log(z)
                entropy = log(u) + log_z * v / u
                moment = sum(count * z**d for d, count in enumerate(depths))
                direct_entropy = sum(count * z**d * (log(moment) - d * log_z)
                                     for d, count in enumerate(depths)) / moment
                assert abs(entropy - direct_entropy) < 1e-12
                r = min(2, h)
                truncated_u = sum(counts[j] * z**-j for j in range(r + 1))
                truncated_v = sum(j * counts[j] * z**-j for j in range(r + 1))
                truncated_entropy = log(truncated_u) + log_z * truncated_v / truncated_u
                bound = sum((1 + j * log_z) * counts[j] * z**-j
                            for j in range(r + 1, h + 1)) / 2
                assert -1e-12 <= entropy - truncated_entropy <= bound + 1e-12
                entropy_tests += 1

    classes = 0
    for r in range(4):
        forest_rows = bounded_forests(r, max_n)
        reassembled = Counter()
        for (leaves, height, roots), ways in trunks.items():
            for counts, forest_ways in forest_rows[roots].items():
                enlarged_n = leaves + sum(counts) - roots
                if counts[0] and enlarged_n <= max_n:
                    reassembled[enlarged_n, height + r, counts] += ways * forest_ways
        assert reassembled == direct[r]
        classes += len(reassembled)
    print(f"{total_trees} plane trees, {classes} size/height/top-profile classes, "
          f"{entropy_tests} entropy and truncation checks.")


def deepest_pgf_bounds(y, steps=4000):
    """Analytic bounds for P(y) with floating-point evaluation of the recurrence."""
    if not 0 <= y < 4:
        raise ValueError("The PGF argument must be between zero and four (exclusive).")
    b = 4.0
    difference = 4 * y / (4 - y)
    for _ in range(steps):
        a = b + difference
        difference *= 1 - 1 / ((a - 1) * (b - 1))
        b += 1 + 1 / (b - 1)
    return difference * (1 - 1 / (b - 1)), difference


def window_pgf_bounds(xs):
    """Evaluate the top-window generating function at marks in [0, 1]."""
    first, rest = xs[0], xs[1:]
    with_deepest = first
    without_deepest = 0.0
    for x in rest:
        with_deepest = x + with_deepest**2 / 4
        without_deepest = x + without_deepest**2 / 4
    lo, hi = deepest_pgf_bounds(with_deepest**2)
    sub_lo, sub_hi = deepest_pgf_bounds(without_deepest**2)
    return lo - sub_hi, hi - sub_lo


def check_pgf():
    for y in (0.0, 0.1, 0.8, 1.0, 2.0, 3.0):
        base = deepest_pgf_bounds(y)
        composed = deepest_pgf_bounds((1 + y / 4)**2)
        assert composed[0] <= 1 + base[1] and 1 + base[0] <= composed[1]
    for r in range(4):
        lo, hi = window_pgf_bounds([1.0] * (r + 1))
        assert lo <= 1 <= hi
    marks = [0.6, 0.8, 0.95]
    lo, hi = window_pgf_bounds(marks)
    with_extra = window_pgf_bounds(marks + [1.0])
    assert max(lo, with_extra[0]) <= min(hi, with_extra[1])
    assert 0 < lo < hi < 1
    print(f"Top-window PGF at {marks} is between {lo:.6f} and {hi:.6f} "
          "(endpoints rounded).")


if __name__ == "__main__":
    check_surgery()
    check_pgf()
