"""Enclose the cosine coefficients of the actual wall at reference radius one.

Run with --wall to export rows. Each row is one real cosine with n>0,
including its conjugate implicitly. The angular index j may be signed.
"""

import argparse
from fractions import Fraction

import finite_packet as fp


def multiple(value, factor):
    q = Fraction(factor)
    return fp.Interval.from_rationals(q, q) * value


def add_sine(table, j, n, value):
    """Accumulate value*sin(j*theta-n*s), maintaining positive n."""
    if n == 0:
        if j != 0:
            raise ArithmeticError("nonzero stationary angular harmonic in k_s")
        return  # Identically zero, before any interval evaluation.
    if n < 0:
        j, n, value = -j, -n, fp.Interval(0, 0) - value
    table[j, n] = table.get((j, n), fp.Interval(0, 0)) + value


def wall_coefficients():
    """Return (h,k) dictionaries of actual cos(j*theta-n*s) amplitude intervals."""
    f, g = fp.device_coefficients()
    values = {mode: fp.radial_values(*mode, Fraction(1)) for mode in f.keys() | g.keys()}
    h, radial_second, boundary_value, source = {}, {}, {}, {}
    for (j, n), amplitude in f.items():
        u, du = values[j, n]
        boundary_value[j, n] = amplitude * u
        h[j, n] = multiple(amplitude * du, Fraction(1, n))
        # Bessel's radial ODE at a=1 gives U''=(n^2+j^2)U-U'.
        radial_second[j, n] = amplitude * (u.times_nonnegative_integer(n*n + j*j) - du)
    for (j, n), amplitude in g.items():
        _, du = values[j, n]
        value = amplitude * du
        if j == 0:
            add_sine(source, 0, n, multiple(value, -1))
        elif j == 1:
            half = multiple(value, Fraction(-1, 2))
            add_sine(source, -1, n, half)
            add_sine(source, 1, n, half)
        else:
            raise ValueError("unexpected angular order in g")
    for j, n in boundary_value:
        for (ell, m), h_right in h.items():
            # The sine is on the first mode and the cosine on the second.
            # These terms represent h f_rr, -h_theta f_theta and -h_s f_s.
            angular_and_axial = multiple(h[j, n] * boundary_value[ell, m], j*ell + n*m)
            half = multiple(radial_second[j, n] * h_right + angular_and_axial, Fraction(1, 2))
            add_sine(source, j + ell, n + m, half)
            add_sine(source, j - ell, n - m, half)
    k = {mode: multiple(value, Fraction(1, mode[1])) for mode, value in source.items()}
    return h, k


def embedding_certificate(h, k):
    sums = [sum(v.magnitude_upper() for v in table.values()) for table in (h, k)]
    # Strict integral rather than rounded-to-nearest bounds on the coefficient norms.
    h_bound, k_bound = (n // fp.SCALE + 1 for n in sums)
    exponent = 1
    while True:
        eps = Fraction(1, 2**exponent)
        max_displacement = eps*h_bound + eps**2*k_bound
        if max_displacement < Fraction(1, 4) and fp.LENGTH / eps**2 > 2:
            break
        exponent += 1
    print(f"{len(h)} terms in h, {len(k)} coefficient locations in k")
    print(f"sum |h_jn| < {h_bound}; sum |k_jn| < {k_bound}")
    min_cells = (fp.LENGTH / eps**2).__ceil__()
    print(f"For 0 < epsilon <= 2^-{exponent}, 3/4 < r_wall < 5/4 and N >= {min_cells}.")
    return exponent


def print_wall(h, k):
    bits = 48
    step = 1 << (fp.BITS - bits)
    print(f"Each real cosine amplitude lies in [lo, hi] / 2^{bits}")
    print("wall\tj\tn\tlo\thi")
    for label, table in (("h", h), ("k", k)):
        for (j, n), value in sorted(table.items(), key=lambda item: (item[0][1], item[0][0])):
            print(f"{label}\t{j}\t{n}\t{value.lo // step}\t{-((-value.hi) // step)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wall", action="store_true", help="print all enclosed h and k coefficients")
    args = parser.parse_args()
    h, k = wall_coefficients()
    embedding_certificate(h, k)
    if args.wall:
        print_wall(h, k)
