"""Enclose first-order pressure matching determinants on the fixed N-220 shells.

Run with Python 3. The finite packet supplies the certified winding profile and
outward dyadic arithmetic. Only rational operations are used in this test.
"""

import sys
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                       "2026-12-09-shaped-wall" / "computations"))
import finite_packet as fp


def box(lo, hi=None):
    return fp.Interval.from_rationals(Fraction(lo), Fraction(lo if hi is None else hi))


def radius(packet, lower, winding_denominator):
    lo = Fraction(lower, 10**10)
    hi = lo + Fraction(1, 10**10)
    rot_lo = box(fp.LENGTH) * fp.averaged_twist(packet, lo)
    rot_hi = box(fp.LENGTH) * fp.averaged_twist(packet, hi)
    target_sq = box(Fraction(2, winding_denominator**2))
    assert rot_lo.lo > 0 and rot_hi.lo > 0
    assert rot_lo.square().hi < target_sq.lo and target_sq.hi < rot_hi.square().lo
    return box(lo, hi)


def radial(j, n, r):
    # U, U' from their positive Bessel series, including a geometric tail.
    assert j in (1, 2) and 0 < n <= 26 and 0 < r.lo <= r.hi <= fp.SCALE
    term = r if j == 1 else r.square()
    u, du = box(0), box(0)
    arg = r.square() * box(Fraction(n*n, 4))
    for k in range(64):
        u += term
        du += box(2*k + j) * term / r
        term = term * arg / box((k + 1) * (k + 1 + j))
    assert Fraction(n*n*(130+j), 4*65*(65+j)*(128+j)) < Fraction(1, 2)
    return (u + fp.Interval(0, 2*term.hi),
            du + fp.Interval(0, 2*(box(128+j) * term / r).hi))


def response(j, n, a, b):
    """A row divided by the nonzero Fourier coefficient and positive U(a)."""
    ua, dua = radial(j, n, a)
    ub, dub = radial(j, n, b)
    ta = ua / (a * dua)
    tb = ua.square() / (b * ub * dub)
    # After r=a+y(b-a), interval rectangles enclose the whole integral,
    # including uncertainty in the two radii.
    pieces = 256
    integral = box(0)
    for k in range(pieces):
        y = box(Fraction(k, pieces), Fraction(k+1, pieces))
        r = a + y * (b - a)
        # r <= 1 physically; independent interval arithmetic loses that relation.
        r = fp.Interval(r.lo, min(r.hi, fp.SCALE))
        u, _ = radial(j, n, r)
        integral += (ua / u).square() / r
    integral = integral * (b - a) / box(pieces)
    cj = box(Fraction(j, n)) * (box(1) / a.square() - box(1) / b.square())
    wronskian = cj / (integral + tb - ta)
    z = box(Fraction(-j, n))/a.square() - wronskian * ta
    return (box(-2*n), box(j)/a.square() - box(n)*z,
            box(2*j)*z/a.square() - box(2)*dua/(ua*box(n)*a.square()*a))


def determinant(rows):
    u, v, w = rows
    total = box(0)
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        total += u[i]*(v[j]*w[k] - v[k]*w[j])
    return total


def dual_lower_bound(amplitudes, mean, modes, rows, det):
    """Lower bound for best peak mismatch divided by epsilon times the pressure jump.

    A physical cosine row is the normalized row times its signed potential
    coefficient evaluated at the interface. Cramer's rule expresses the round
    mean row in those physical rows. The proportional trial uses the full packet.
    """
    dual_norm_upper = 0
    for i, mode in enumerate(modes):
        replaced = list(rows)
        replaced[i] = mean
        dual = determinant(replaced) / (det * amplitudes[mode])
        dual_norm_upper += dual.magnitude_upper()
    return Fraction(fp.SCALE, 2 * dual_norm_upper)


def search_triples(a, b, amplitudes, mean):
    rows = {}
    for j, n in amplitudes:
        try:
            rows[j, n] = response(j, n, a, b)
        except ArithmeticError as error:
            if str(error) != "pivot interval contains zero":
                raise
            # A wide interval in the Neumann response cannot certify this row.
    best = (Fraction(0), ())
    for modes in combinations(rows, 3):
        triple = [rows[mode] for mode in modes]
        det = determinant(triple)
        if det.magnitude_lower() and all(amplitudes[m].magnitude_lower() for m in modes):
            bound = dual_lower_bound(amplitudes, mean, modes, triple, det)
            if bound > best[0]:
                best = bound, modes
    return best


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true",
                        help="compare triples from the entire 26-mode packet")
    args = parser.parse_args()
    packet, _ = fp.device_coefficients()
    inner = radius(packet, 4727775906, 8)
    outer = radius(packet, 5216421740, 2)
    for name, a, b, modes, bounds, dual_modes, error_bounds in [
        ("inner torus", inner, outer, [(1, 1), (1, 15), (2, 8)], (2877, 2914),
         [(1, 13), (2, 12), (2, 20)], (1796, 1675558)),
        ("outer torus", outer, box(1), [(1, 1), (1, 15), (2, 2)], (910, 1074),
         [(1, 13), (2, 8), (2, 22)], (843, 3684134)),
        ("inner torus directly to wall", inner, box(1),
         [(1, 1), (1, 15), (2, 2)], (1364, 1672),
         [(1, 13), (2, 8), (2, 22)], (330, 1675558))]:
        for mode in modes:
            assert packet[mode].magnitude_lower() > 0
        rows = [response(j, n, a, b) for j, n in modes]
        value = determinant(rows)
        lower, upper = bounds
        assert 0 < lower * fp.SCALE < value.lo <= value.hi < upper * fp.SCALE, (name, value)
        print(name, modes, "normalized determinant in",
              (value.lo // fp.SCALE, -((-value.hi) // fp.SCALE)))
        amplitudes = {(j, n): coef * radial(j, n, a)[0] for (j, n), coef in packet.items()}
        mean = (box(1), box(0), box(1) / a.square())
        dual_rows = [response(j, n, a, b) for j, n in dual_modes]
        dual_det = determinant(dual_rows)
        assert dual_det.magnitude_lower() > 0
        lower_error = dual_lower_bound(amplitudes, mean, dual_modes, dual_rows, dual_det)
        upper_error = Fraction(sum(2 * n * v.magnitude_upper() for (_, n), v in amplitudes.items()),
                               fp.SCALE)
        assert error_bounds[0] < lower_error and upper_error < error_bounds[1]
        print("  scaled peak error, asymptotic lower and upper certificates", error_bounds)
        if args.search:
            best, best_modes = search_triples(a, b, amplitudes, mean)
            print("  strongest replayed triple", best_modes, "lower bound", best.__floor__())


if __name__ == "__main__":
    main()
