"""Enclose the first-order harmonic transmission and limiting full-turn rotation.

Run with Python 3. The original N-220 packet, radial Bessel tail estimates and
384-bit outward-rounded intervals come from the neighboring finite_packet.py.
This checker uses positive comparison for the annular transfer matrix.
"""

from fractions import Fraction as F
from functools import cache
from math import isqrt
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                       "2026-12-09-shaped-wall" / "computations"))
import finite_packet as packet

I = packet.Interval
SCALE = packet.SCALE
S_LO = F("0.1288")
S_HI = F("0.1289")
COLLARS = ((F(7, 16), F(15, 32), F(31, 64), 8),
           (F(1, 2), F(33, 64), F(17, 32), 2))
radial = cache(packet.radial_values)


def enclosure(lo, hi=None):
    return I.from_rationals(F(lo), F(lo if hi is None else hi))


def sqrt_bounds(x):
    if x.lo < 0:
        raise ArithmeticError("negative square-root input")
    upper = isqrt(x.hi * SCALE)
    return I(isqrt(x.lo * SCALE), upper + int(upper**2 < x.hi * SCALE))


def series(z, odd):
    """Sum z^j/(2j+odd)! for 0 <= z <= 1, with a geometric tail."""
    if z.lo < 0 or z.hi > SCALE:
        raise ArithmeticError("series majorant requires 0 <= z <= 1")
    total = enclosure(0)
    term = enclosure(1)
    for j in range(32):
        total += term
        term = term * z / enclosure((2*j + 1 + odd) * (2*j + 2 + odd))
    return I(total.lo, total.hi + 2 * term.hi)


def shell_row(j, n, a_lo, a_hi):
    """Enclose P21,P22 of (u,r u') from radius a to b=1."""
    t = enclosure(1-a_hi, 1-a_lo)
    off12 = enclosure(1, 1/a_lo)
    off21 = enclosure(n*n*a_lo + j*j, n*n + j*j/a_lo)
    z = t.square() * off12 * off21
    return t * off21 * series(z, 1), series(z, 0)


def transmission(j, n, s, a_lo, a_hi):
    """Multiplier on the coefficient of U_j(n,r) sin(j theta - n z)."""
    a = enclosure(a_lo, a_hi)
    Be = sqrt_bounds(enclosure(1) - enclosure(F(3, 4)) * s)
    K = a * sqrt_bounds(s)
    Fa = enclosure(j) * K / a.square() - enclosure(n) * Be
    Fb = enclosure(j) * K - enclosure(n) * Be
    if Fa.hi >= 0 or Fb.hi >= 0:
        raise ArithmeticError("unexpected helicity or interval straddles a resonance")
    # Each U and U' has a nonnegative power series, hence both increase in r.
    ul, dul = radial(j, n, a_lo)
    uh, duh = radial(j, n, a_hi)
    u, du = I(ul.lo, uh.hi), I(dul.lo, duh.hi)
    C, D = shell_row(j, n, a_lo, a_hi)
    denominator = C * (enclosure(n*n) * u / du - s / a) + D * a * Fa.square()
    if denominator.lo <= 0:
        raise ArithmeticError("unresolved interface transmission denominator")
    return (Fa * Fb / denominator) * (radial(j, n, F(1))[1] / du)


def shown(x, digits):
    """Two outward decimal bounds rendered without floating point."""
    d = 10**digits
    lo = x.lo * d // SCALE
    hi = -((-x.hi * d) // SCALE)
    def fmt(i):
        absolute = abs(i)
        sign = "-" if i < 0 else ""
        return f"{sign}{absolute//d}.{absolute%d:0{digits}d}"
    return f"[{fmt(lo)}, {fmt(hi)}]"


def mode_bounds(a_lo, a_hi, source):
    s = enclosure(S_LO, S_HI)
    return {key: transmission(*key, s, a_lo, a_hi) for key in source}


def run_geometry(name, multipliers, source):
    actual = {key: value * multipliers[key] for key, value in source.items()}
    print(name, "range of mode multipliers", shown(I(min(t.lo for t in multipliers.values()),
                                                     max(t.hi for t in multipliers.values())), 6))
    for before, left, right, den in COLLARS:
        rot = [enclosure(packet.LENGTH) * packet.averaged_twist(actual, r)
               for r in (before, left, right)]
        target2 = enclosure(F(2, den**2))
        if not (rot[1].lo > 0 and rot[1].square().hi < target2.lo and
                target2.hi < rot[2].square().lo):
            raise ArithmeticError(f"failed target sqrt(2)/{den}: {shown(rot[1],6)}, {shown(rot[2],6)}")
        backward = (rot[1] - rot[0]) / enclosure((left**2-before**2)/2)
        if backward.lo <= 0:
            raise ArithmeticError("action shear unresolved")
        print(f"  sqrt(2)/{den}: rotation at {left} {shown(rot[1], 6)}, "
              f"at {right} {shown(rot[2], 6)}, backward secant {shown(backward, 4)}")


def main():
    # Nominal SI pressure 2 n_e T for fully ionized equimolar D-T, T_i=T_e.
    pressure = 2 * 10**20 * 10**4 * F("1.602176634e-19")
    mu_lo, mu_hi = F("1.256637060e-6"), F("1.256637063e-6")
    if not S_LO <= 8*mu_lo*pressure/25 <= 8*mu_hi*pressure/25 <= S_HI:
        raise ArithmeticError("nominal reference lies outside the s box")
    source, _ = packet.device_coefficients()
    for j, n in source:
        # Transparent interface at zero pressure. The test checks the numerical
        # formula, signs and shell comparison enclosures at a nonzero gap.
        ident = transmission(j, n, enclosure(0), F(999, 1000), F(999, 1000))
        if not ident.lo <= SCALE <= ident.hi:
            raise ArithmeticError(f"zero-pressure transmission fixture failed at {j},{n}")
    # Outer radius is one in the packet geometry. b/a=1.001 corresponds to
    # a physical 1 mm gap when the *plasma* minor radius is one metre.
    run_geometry("1 mm per metre of core radius", mode_bounds(F(1000,1001), F(1000,1001), source), source)
    run_geometry("upper close-wall gap", mode_bounds(1/(1+S_HI/16), 1/(1+S_LO/16), source), source)

    # Cover the whole gap range. Taking a hull for each multiplier is safe
    # even though it discards the correlations between the transmitted modes.
    count = 16
    slices = [mode_bounds(1/(1+S_HI*F(i+1,16*count)),
                          1/(1+S_LO*F(i,16*count)), source) for i in range(count)]
    whole = {key: I(min(row[key].lo for row in slices), max(row[key].hi for row in slices))
             for key in source}
    run_geometry("all gaps 1 <= b/a <= 1+s/16", whole, source)


if __name__ == "__main__":
    main()
