"""Check necessary size bounds for the actual N-220 wall using rational arithmetic."""

from fractions import Fraction
from math import ceil, floor, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                       "2026-12-09-shaped-wall" / "computations"))
from finite_packet import LENGTH, SCALE
from wall_fourier import wall_coefficients


def wall_value(coefficients, cosine_weights):
    """Sum exact cosine weights times the original outward dyadic enclosures."""
    lower = Fraction(0)
    upper = Fraction(0)
    for mode, interval in coefficients.items():
        weight = cosine_weights[mode]
        endpoints = (weight * interval.lo / SCALE, weight * interval.hi / SCALE)
        lower += min(endpoints)
        upper += max(endpoints)
    return lower, upper


def chebyshev_weights(modes, cos_s):
    """At theta=0, cos(j theta - n s) is T_n(cos s)."""
    values = [Fraction(1), cos_s]
    for _ in range(2, max(n for _, n in modes) + 1):
        values.append(2 * cos_s * values[-1] - values[-2])
    return {(j, n): values[n] for j, n in modes}


def multiply(first, second):
    a, b = first
    c, d = second
    return a * c - b * d, a * d + b * c


def circle_powers(half_angle_tangent, largest_index):
    """Positive and negative powers of the unit complex rational point."""
    t = half_angle_tangent
    unit = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
    powers = {0: (Fraction(1), Fraction(0))}
    for index in range(1, largest_index + 1):
        real, imag = multiply(powers[index - 1], unit)
        powers[index] = real, imag
        powers[-index] = real, -imag
    return powers


def rational_point_weights(modes, theta_tangent, s_tangent):
    theta = circle_powers(theta_tangent, max(abs(j) for j, _ in modes))
    s = circle_powers(s_tangent, max(n for _, n in modes))
    return {(j, n): multiply(theta[j], s[-n])[0] for j, n in modes}


def certify_point(h, k, weights, expected_h, expected_k, cutoff, repeats):
    lower_h, upper_h = wall_value(h, weights)
    lower_k, upper_k = wall_value(k, weights)
    assert (floor(lower_h), ceil(upper_h)) == expected_h
    assert (floor(lower_k), ceil(upper_k)) == expected_k
    assert 0 < expected_h[0] and expected_k[1] < 0
    # Nonnegative radius requires y^2+h*y+k>=0 for y=1/epsilon.
    # This upper bounding polynomial increases for y>=0.
    polynomial = cutoff**2 + expected_h[1] * cutoff + expected_k[1]
    assert polynomial < 0
    # The interval loss does not change even the integer part of the root.
    next_integer = cutoff + 1
    assert next_integer**2 + expected_h[0] * next_integer + expected_k[0] > 0
    assert ceil(LENGTH * cutoff**2) == repeats
    print(f"h in {expected_h}, k in {expected_k}")
    print(f"epsilon < 1/{cutoff}, polynomial at cutoff {polynomial}, N >= {repeats}")


def certify_minor_radii(h, k, cutoff, repeats):
    epsilon = Fraction(1, cutoff)
    amplitudes = {}
    for table, factor in ((h, epsilon), (k, epsilon**2)):
        for mode, coefficient in table.items():
            term = factor * Fraction(coefficient.magnitude_upper(), SCALE)
            amplitudes[mode] = amplitudes.get(mode, Fraction(0)) + term
    max_radius = 1 + sum(amplitudes.values())
    mean_square = 1 + sum(term**2 for term in amplitudes.values()) / 2
    # Bound the signed cubic Jacobian correction by max_radius * mean_square.
    volume_radius_squared = mean_square * (1 + 2 * max_radius / (3 * repeats))
    assert max_radius < Fraction(21536, 10000)
    assert volume_radius_squared < Fraction(10292, 10000)**2
    assert repeats > 470810612 * max_radius
    assert repeats**2 > 985229228**2 * volume_radius_squared
    print("r_max < 2.1536, a_volume < 1.0292 in reference-length units")
    print("R/r_max > 470810612 and R/a_volume > 985229228")


def main():
    if not __debug__:
        raise RuntimeError("run without -O to retain exact certificate assertions")
    h, k = wall_coefficients()
    modes = h.keys() | k.keys()
    assert LENGTH == Fraction(1, 2**37)
    assert len(h) == 26 and len(k) == 114 and all(n > 0 for _, n in modes)

    numerator = 5980552868617083604693989464520890
    coefficient = k[-1, 21]
    assert (-1, 21) not in h
    assert numerator * SCALE <= coefficient.lo * 2**48
    assert coefficient.hi * 2**48 <= (numerator + 1) * SCALE
    assert ceil(LENGTH * Fraction(numerator, 2**49)) == 77296835
    print("single cosine with its conjugate: N >= 77296835")

    print("theta=0, cos(s)=-29/400")
    certify_point(h, k, chebyshev_weights(modes, Fraction(-29, 400)),
                  (198346955, 198346956),
                  (-140757348412320146287, -140757348412320146286),
                  11765361228, 1007165155)

    cutoff, repeats = 11804727715, 1013916310
    print("tan(theta/2)=1/19, tan(s/2)=85/79")
    weights = rational_point_weights(modes, Fraction(1, 19), Fraction(85, 79))
    # These are the literal upper endpoints used by nominal_point_repeats.
    certify_point(h, k, weights, (110664957, 110664958),
                  (-140657966128602994358, -140657966128602994357), cutoff, repeats)
    assert cutoff**2 + 110664958 * cutoff - 140657966128602994357 == -6531962162
    assert divmod(cutoff**2, 2**37) == (1013916309, 8136146377)

    # An additive error <= 1/100 at the test point still excludes N <= 10^9.
    threshold_squared = 10**9 * 2**37
    threshold_upper = isqrt(threshold_squared) + 1
    assert threshold_upper == 11723436078
    assert (Fraction(101, 100) * threshold_squared + 110664958 * threshold_upper
            - 140657966128602994357) < 0
    print("additive wall error <= 1/100 at the test point: N > 1000000000")
    certify_minor_radii(h, k, cutoff, repeats)


if __name__ == "__main__":
    main()
