"""Enclose a paired wall patch of the N-220 guide using its original interval packet.

Angles are in radians. Curvature, magnetic strength and the potential coordinate
use the unit minor radius and unit unperturbed guide.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

PACKET = Path(__file__).resolve().parents[2] / "2026-12-09-shaped-wall" / "computations"
sys.path.insert(0, str(PACKET))
from finite_packet import Interval, SCALE, device_coefficients, radial_values


def integer_interval(n):
    return Interval(n * SCALE, n * SCALE)


def bounds(interval):
    return Q(interval.lo, SCALE), Q(interval.hi, SCALE)


def cosine_bounds(x):
    # On the range used here the alternating tail after degree 10 starts positive.
    lower = sum((-1) ** i * x ** (2 * i) / factorial(2 * i) for i in range(6))
    return lower, lower + x ** 12 / factorial(12)


def check_patch():
    packet, _ = device_coefficients()
    zero = integer_interval(0)
    strength = {1: zero, 2: zero}
    axial = {1: zero, 2: zero}
    phase_strength = phase_convexity = phase_axial = Q(0)
    for (j, n), amplitude in packet.items():
        mode = amplitude * radial_values(j, n, Q(1))[0]
        sign = 1 if ((n - j) // 2) % 2 == 0 else -1
        strength[j] += integer_interval(-n * sign) * mode
        axial[j] += integer_interval(-n * n * sign) * mode
        magnitude = Q(mode.magnitude_upper(), SCALE)
        phase_strength += n ** 2 * magnitude
        phase_convexity += j ** 2 * n ** 2 * magnitude
        phase_axial += n ** 3 * magnitude

    unit = 10 ** 9
    a_lo, a_hi = bounds(strength[1])
    b_lo, b_hi = bounds(strength[2])
    c_lo, c_hi = bounds(axial[1])
    d_lo, d_hi = bounds(axial[2])
    assert Q("4.61") * unit < a_lo <= a_hi < Q("4.62") * unit
    assert Q("-9.49") * unit < b_lo <= b_hi < Q("-9.48") * unit
    assert 95 * unit < c_lo <= c_hi < 96 * unit
    assert -204 * unit < d_lo <= d_hi < -203 * unit
    assert phase_strength < 300 * unit
    assert phase_convexity < 910 * unit
    assert phase_axial < 6500 * unit

    half_phase = Q("0.002")
    left = Q("0.10")
    start = Q("0.37")
    stop = Q("0.48")
    right = Q("0.65")
    curvature = -a_hi - 4 * b_hi * cosine_bounds(2 * right)[0]
    assert curvature - half_phase * phase_convexity > 3 * unit

    def level_gap(x, y):
        """Lower bound on G(x)-G(y) at the central phase, for x>y≥0."""
        cx_lo, _ = cosine_bounds(x)
        _, cy_hi = cosine_bounds(y)
        _, c2x_hi = cosine_bounds(2 * x)
        c2y_lo, _ = cosine_bounds(2 * y)
        return a_hi * (cx_lo - cy_hi) + b_hi * (c2x_hi - c2y_lo)

    assert level_gap(start, left) - 2 * half_phase * phase_strength > Q("0.7") * unit
    assert level_gap(right, stop) - 2 * half_phase * phase_strength > 1 * unit
    # At the central phase f_ss = sin(y)(c+2d cos(y)).
    # Use the same positive margin for the right arc and inverse left arc.
    bracket = -c_hi - 2 * d_hi * cosine_bounds(right)[0]
    sine = left - left ** 3 / 6
    assert sine * bracket - half_phase * phase_axial > 9 * unit
    # After a 1% area Jacobian loss the patch alone exceeds the mean wall cap.
    fraction = Q("0.99") * 2 * half_phase * (stop - start) / (4 * Q(22, 7) ** 2)
    assert fraction > Q("0.000011")
    assert fraction * 104000000 > 1144
    print("Paired wall patch verified: scaled convexity > 3e9, "
          "endpoint gaps > 0.7e9 and 1e9, opposite axial signal magnitudes > 9e9.")
    print("Physical area fraction > 0.000011; mean gross incidence > 1144 W/m².")


if __name__ == "__main__":
    check_patch()
