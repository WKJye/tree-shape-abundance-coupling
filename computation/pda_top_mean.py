"""Bound the limiting mean of sqrt(n) J for fixed deep-leaf tilt z > 1.

The endpoints implement analytic inequalities in ordinary floating point.
Run directly for z=2, or pass --z and numerical resolution options.
"""
import argparse
import math


def abel_difference(lo, hi, dlo, dhi, steps):
    """P(hi)-P(lo) and its derivative for positive input directions."""
    a = 16 / (4 - lo)
    b = 16 / (4 - hi)
    gap = (hi - lo) * a * b / 16
    da = a * a * dlo / 16
    db = b * b * dhi / 16
    for _ in range(steps):
        al, bl = a - 1, b - 1
        gap *= 1 - 1 / (al * bl)
        da *= 1 - 1 / (al * al)
        db *= 1 - 1 / (bl * bl)
        a += 1 + 1 / al
        b += 1 + 1 / bl

    def remainder(x):
        return (x - 1) ** -3 + 0.5 * (x - 1) ** -2

    value = gap - math.log1p(gap / a)
    slope = db * (1 - 1 / b) - da * (1 - 1 / a)
    return (value - gap * remainder(a), value,
            slope - db * remainder(b), slope + da * remainder(a))


def entropy_integrand(t, weights, beta, steps):
    """Enclose E[(exp(-2t)-exp(-tU))/t + beta V exp(-tU)]."""
    lo, hi = 0.0, math.exp(-t)
    dlo = dhi = 0.0
    for level, weight in enumerate(weights[1:], start=1):
        x = math.exp(-t * weight)
        dx = level * weight * x
        dlo, dhi = dx + lo * dlo / 2, dx + hi * dhi / 2
        lo, hi = x + lo * lo / 4, x + hi * hi / 4
    p_lo, p_hi, v_lo, v_hi = abel_difference(
        lo * lo, hi * hi, 2 * lo * dlo, 2 * hi * dhi, steps)
    base = math.exp(-2 * t)
    return (max(0.0, (base - p_hi) / t) + beta * max(0.0, v_lo),
            max(0.0, (base - p_lo) / t) + beta * max(0.0, v_hi))


def missing_entropy(z, layers):
    # mu_j <= (4/3)(j+2), for j>=1. Sum the geometric polynomial tail.
    b = math.log(z)
    q = 1 / z
    start = layers + 1
    g0 = 1 / (1 - q)
    g1 = q * g0 * g0
    g2 = q * (1 + q) * g0 ** 3
    return (2 / 3) * q ** start * (
        (start + 2) * g0 + g1
        + b * (start * (start + 2) * g0 + (2 * start + 2) * g1 + g2))


def mean_bounds(z, layers, ratio, steps):
    if not (z > 1 and layers >= 0 and 1 < ratio <= 2 and steps >= 1):
        raise ValueError("Need z>1, layers>=0, 1<ratio<=2, and steps>=1")
    beta = math.log(z)
    weights = [z ** (-j) for j in range(layers + 1)]
    mu = [4.0] + [4 * (j + 2) / 3 for j in range(1, layers + 1)]
    eu = sum(m * w for m, w in zip(mu, weights))
    ev = sum(j * m * w for j, (m, w) in enumerate(zip(mu, weights)))
    t, stop = 1e-5, 18.0
    lower = math.log(2)
    upper = lower + t * (eu - 2 + beta * ev)
    _, previous_upper = entropy_integrand(t, weights, beta, steps)
    while t < stop:
        next_t = min(t * ratio, stop)
        next_lower, next_upper = entropy_integrand(next_t, weights, beta, steps)
        lower += (next_t - t) * next_lower
        upper += (next_t - t) * previous_upper
        t, previous_upper = next_t, next_upper
    upper += math.exp(-2 * stop) * (1 / stop + beta * ev) / 2
    upper += missing_entropy(z, layers)
    scale = math.sqrt(math.pi) / (6 * math.log(2))
    return lower * scale, upper * scale


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z", type=float, default=2.0)
    parser.add_argument("--layers", type=int, default=26)
    parser.add_argument("--grid-ratio", type=float, default=1.002)
    parser.add_argument("--steps", type=int, default=256)
    args = parser.parse_args()
    bounds = mean_bounds(args.z, args.layers, args.grid_ratio, args.steps)
    print("Limiting mean bounds (floating-point evaluation): %.8f to %.8f" % bounds)
