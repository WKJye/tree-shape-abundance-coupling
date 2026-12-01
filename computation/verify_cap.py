"""Small PDA trees: capped optimizers, depth lower sums and level-count identities."""

from fractions import Fraction
from functools import cache
from math import exp, isclose, log, sqrt

from verify_depth_ranks import leaf_paths, trees


def entropy(p):
    return -sum(x * log(x) for x in p if x)


def depth(p, d):
    return sum(x * y for x, y in zip(p, d))


def fixed_temperature(d, k, t):
    """For sorted depths, assign saturated coordinates before the Gibbs tail."""
    cap = 1 / k
    if k == len(d):
        return [cap] * len(d)
    z = [exp(-t * x) for x in d]
    for saturated in range(len(d)):
        rest = 1 - saturated * cap
        total = sum(z[saturated:])
        if rest * z[saturated] / total <= cap + 1e-14:
            return [cap] * saturated + [rest * w / total for w in z[saturated:]]
    raise AssertionError("Unreachable normalization")


def optimize(d, k):
    a, b = 0., log(2)
    for _ in range(52):
        t = (a + b) / 2
        p = fixed_temperature(d, k, t)
        if entropy(p) > t * depth(p, d):
            a = t
        else:
            b = t
    return fixed_temperature(d, k, (a + b) / 2)


@cache
def grid(k, n, units):
    """All feasible vectors with coordinate denominator units."""
    upper = int(units / k)

    def generate(slots, remaining):
        if slots == 1:
            if remaining <= upper:
                yield (remaining / units,)
            return
        low = max(0, remaining - (slots - 1) * upper)
        for x in range(low, min(remaining, upper) + 1):
            for tail in generate(slots - 1, remaining - x):
                yield (x / units,) + tail

    return tuple((p, entropy(p)) for p in generate(n, units))


def check():
    count_tree = count_model = count_grid = 0
    for n in range(2, 8):
        shapes = set()
        for tree in trees(n):
            paths = list(leaf_paths(tree))
            levels = [1]
            prefixes = {p[:i] for p in paths for i in range(len(p) + 1)}
            depths = sorted(map(len, paths))
            for h in range(1, max(depths) + 2):
                levels.append(sum(len(p) == h for p in prefixes))
                assert 2 * sum(d < h for d in depths) == sum(levels[:-1]) + 1 - levels[-1]
            shapes.add(tuple(depths))
            count_tree += 1
        for d in shapes:
            for k in {Fraction(n), Fraction(2), Fraction(5, 2)}:
                if k > n:
                    continue
                p = optimize(d, float(k))
                t = entropy(p) / depth(p, d)
                assert max(p) <= 1 / k + 1e-12 and min(p) > 0 and abs(sum(p) - 1) < 1e-12
                if k <= 2 ** d[0]:
                    assert isclose(t, log(2), abs_tol=1e-12)
                q = [min(1 / k, max(0, 1 - i / k)) for i in range(n)]
                l_min = depth(q, d)
                layer_sum = sum(max(0, 1 - sum(x < h for x in d) / k) for h in range(1, max(d) + 1))
                assert l_min == layer_sum
                assert entropy(q) / l_min <= t + 1e-12
                z = sum(exp(-x / sqrt(k)) for x in d)
                assert l_min * t <= l_min / sqrt(k) + max(0, log(z)) + 1e-12
                for v, ent in grid(k, n, 12):
                    assert depth(v, d) >= l_min - 1e-12 and ent <= t * depth(v, d) + 1e-12
                    count_grid += 1
                count_model += 1
    print(f"Trees: {count_tree}; distinct depth/cap cases: {count_model}; grid comparisons: {count_grid}.")


if __name__ == "__main__":
    check()
