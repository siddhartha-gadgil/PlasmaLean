"""Check finite Fourier--Bessel interpolation for r=1/2, D=6 using integer bounds.

Run with Python 3. No external packages, floating-point operations, or stored
approximations are used. The matrix rows are n^q U (q=0,...,6), followed by
n^q U' (q=0,...,5), with columns in ascending positive frequency order.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import factorial


BITS = 384
SCALE = 1 << BITS
TERMS = 128
ROWS = [(False, q) for q in range(7)] + [(True, q) for q in range(6)]
ORDERS = (0, 1, 3)
LENGTH = Fraction(1, 2**37)
FREQUENCIES = {j: tuple(range(first, first + 26, 2)) for j, first in ((0, 2), (1, 1), (2, 2))}


@dataclass(frozen=True)
class Interval:
    """The endpoints represent integers times 2^(-BITS)."""

    lo: int
    hi: int

    def __post_init__(self):
        if self.lo > self.hi:
            raise ArithmeticError("reversed endpoints")

    @classmethod
    def from_rationals(cls, lo, hi):
        return cls((lo * SCALE).__floor__(), (hi * SCALE).__ceil__())

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __mul__(self, other):
        products = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(products) // SCALE, -((-max(products)) // SCALE))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ArithmeticError("pivot interval contains zero")
        reciprocal = Interval(SCALE**2 // other.hi, -((-SCALE**2) // other.lo))
        return self * reciprocal

    def times_nonnegative_integer(self, n):
        if n < 0:
            raise ValueError("multiplier must be nonnegative")
        return Interval(n * self.lo, n * self.hi)

    def magnitude_upper(self):
        return max(abs(self.lo), abs(self.hi))

    def magnitude_lower(self):
        return max(0, self.lo, -self.hi)

    def square(self):
        return Interval(self.magnitude_lower()**2 // SCALE,
                        -((-self.magnitude_upper()**2) // SCALE))


def radial_values(j, n, r=Fraction(1, 2)):
    """Enclose U=2^j j! I_j(nr)/n^j and its derivative at positive rational r."""
    if r <= 0:
        raise ValueError("positive radius required")
    term = r**j
    total = Fraction()
    derivative = Fraction()
    for k in range(TERMS):
        total += term
        derivative += (2 * k + j) * term / r
        term *= (n * r)**2 / (4 * (k + 1) * (k + j + 1))
    k = TERMS
    ratio = (n * r)**2 / (4 * (k + 1) * (k + j + 1))
    derivative_ratio = ratio * Fraction(2 * k + j + 2, 2 * k + j)
    # Both ratios decrease for later indices, hence each remaining positive
    # series is at most twice its first omitted term.
    if max(ratio, derivative_ratio) > Fraction(1, 2):
        raise ArithmeticError("uncertified Bessel tail")
    return (Interval.from_rationals(total, total + 2 * term),
            Interval.from_rationals(derivative, derivative + 2 * (2 * k + j) * term / r))


def target(j, radial_derivative, q, order):
    """Exact Taylor coefficient [n^order] of the indicated matrix row."""
    power = order - q
    if power < 0 or power % 2:
        return Fraction()
    k = power // 2
    coeff = Fraction(factorial(j), 2**j * 16**k * factorial(k) * factorial(k + j))
    return 2 * (2 * k + j) * coeff if radial_derivative else coeff


def certify(j, frequencies):
    count = len(ROWS)
    if len(frequencies) != count or len(set(frequencies)) != count:
        raise ValueError("13 distinct frequencies are required")
    values = [radial_values(j, n) for n in frequencies]
    augmented = []
    for radial_derivative, q in ROWS:
        row = [v[radial_derivative].times_nonnegative_integer(n**q)
               for n, v in zip(frequencies, values)]
        for order in ORDERS:
            rhs = target(j, radial_derivative, q, order)
            row.append(Interval.from_rationals(rhs, rhs))
        augmented.append(row)

    determinant = Interval(SCALE, SCALE)
    sign = 1
    for k in range(count):
        # Choose the largest certified distance from zero among available rows.
        pivot_row = max(range(k, count), key=lambda i: augmented[i][k].magnitude_lower())
        if pivot_row != k:
            augmented[k], augmented[pivot_row] = augmented[pivot_row], augmented[k]
            sign = -sign
        pivot = augmented[k][k]
        if pivot.magnitude_lower() == 0:
            raise ArithmeticError(f"no nonzero pivot at column {k}")
        determinant = determinant * pivot
        for i in range(k + 1, count):
            multiplier = augmented[i][k] / pivot
            for col in range(k + 1, count + len(ORDERS)):
                augmented[i][col] = augmented[i][col] - multiplier * augmented[k][col]
    if sign < 0:
        determinant = Interval(-determinant.hi, -determinant.lo)
    if determinant.magnitude_lower() == 0:
        raise ArithmeticError("determinant sign unresolved")

    solution_bounds = []
    solutions = {}
    for rhs in range(len(ORDERS)):
        solution = [None] * count
        for k in reversed(range(count)):
            v = augmented[k][count + rhs]
            for col in range(k + 1, count):
                v = v - augmented[k][col] * solution[col]
            solution[k] = v / augmented[k][k]
        # Strict dyadic upper bound on the sum of absolute exact coefficients.
        solution_bounds.append(sum(v.magnitude_upper() for v in solution).bit_length() - BITS)
        solutions[ORDERS[rhs]] = solution
    lower_exp = determinant.magnitude_lower().bit_length() - 1 - BITS
    upper_exp = determinant.magnitude_upper().bit_length() - BITS
    return ("+" if determinant.lo > 0 else "-", lower_exp, upper_exp, solution_bounds, solutions)


def averaged_twist(packet, r):
    """Enclose Omega for the actual translated-quadrupole potential."""
    radius = Interval.from_rationals(r, r)
    radius_squared = radius.square()
    total = Interval(0, 0)
    for (j, n), coefficient in packet.items():
        u, derivative = radial_values(j, n, r)
        slope = (radius * derivative - u) / radius_squared
        terms = (u / radius).square().times_nonnegative_integer(n**2) + slope.square()
        terms += (u / radius_squared).square().times_nonnegative_integer(j*j - 1)
        prefactor = Fraction(j, 2*n)
        total += (Interval.from_rationals(prefactor, prefactor) * coefficient.square() * terms)
    return total


def device_coefficients(systems=None):
    """Return (f,g) dicts mapping (j,n) to the actual scaled-amplitude intervals.

    Individual endpoints are .lo/SCALE and .hi/SCALE. The f basis is
    U_j sin(j*theta-n*s). The g bases are I_0(n*r) sin(n*s) and
    U_1 cos(theta) sin(n*s). The device uses the fixed LENGTH above.
    """
    if systems is None:
        systems = {j: certify(j, ns)[-1] for j, ns in FREQUENCIES.items()}
    f, g = {}, {}
    for j, ns in FREQUENCIES.items():
        for index, n in enumerate(ns):
            c = systems[j]
            if j in (1, 2):
                factor = Fraction(1 if j == 2 else -1, 2)
                f[j, n] = Interval.from_rationals(factor, factor) * c[0][index]
            if j == 0:
                inv16 = Interval(SCALE // 16, SCALE // 16)
                g[j, n] = Interval(0, 0) - c[3][index] - inv16 * c[1][index]
            if j == 1:
                factor = 1 / LENGTH + Fraction(1, 4)
                g[j, n] = Interval.from_rationals(factor, factor) * c[1][index]
    return f, g


def print_coefficients(f, g):
    """Round the full-precision enclosures outwards to a compact TSV."""
    bits = 48
    step = 1 << (BITS - bits)
    print(f"Coefficient rows represent [lo, hi] / 2^{bits}")
    print("packet\tj\tn\tlo\thi")
    for label, packet in (("f", f), ("g", g)):
        for (j, n), c in packet.items():
            print(f"{label}\t{j}\t{n}\t{c.lo // step}\t{-((-c.hi) // step)}")


def certify_collars(packet):
    """Check integer Omega enclosures, rotation targets, and convex secant bounds."""
    expected = {
        Fraction(7, 16): 9_339_709_342,
        Fraction(15, 32): 21_741_637_742,
        Fraction(31, 64): 33_545_826_290,
        Fraction(1, 2): 52_138_798_714,
        Fraction(33, 64): 81_622_734_754,
        Fraction(17, 32): 128_689_114_725,
    }
    for r, floor in expected.items():
        value = averaged_twist(packet, r)
        if not (floor * SCALE < value.lo and value.hi < (floor + 1) * SCALE):
            raise ArithmeticError(f"failed twist enclosure at radius {r}")
        print(f"  {floor} < Omega({r}) < {floor + 1}")
    collars = (
        (Fraction(7, 16), Fraction(15, 32), Fraction(31, 64), 8, 6),
        (Fraction(1, 2), Fraction(33, 64), Fraction(17, 32), 2, 27),
    )
    for before, lower, upper, denominator, slope_bound in collars:
        if not (LENGTH**2 * (expected[lower] + 1)**2
                < Fraction(2, denominator**2) < LENGTH**2 * expected[upper]**2):
            raise ArithmeticError("rotation is outside the certified twist interval")
        delta_action = (lower**2 - before**2) / 2
        secant = LENGTH * (expected[lower] - expected[before] - 1) / delta_action
        if secant <= slope_bound:
            raise ArithmeticError("insufficient lower bound for the twist derivative")
        print(f"  r in [{lower},{upper}]: target sqrt(2)/{denominator}, "
              f"d(L*Omega)/dI > {slope_bound}, L=2^-37")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coefficients", action="store_true",
                        help="also print enclosing intervals for the actual f and g amplitudes")
    args = parser.parse_args()
    systems = {}
    for j, ns in FREQUENCIES.items():
        sign, low, high, coeff, solutions = certify(j, ns)
        print(f"j={j}, frequencies={ns}")
        print(f"  sign(det)={sign}, 2^{low} <= |det| < 2^{high}")
        print(f"  coefficient l1-norm < 2^k for orders {ORDERS}: k={tuple(coeff)}")
        systems[j] = solutions
    f, g = device_coefficients(systems)
    certify_collars(f)
    if args.coefficients:
        print_coefficients(f, g)
