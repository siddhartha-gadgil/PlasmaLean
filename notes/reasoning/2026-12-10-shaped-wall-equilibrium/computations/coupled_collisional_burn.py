"""Positive lower bounds on the accepted thermal D–T rate for two temperatures.

Run with Python 3, standard library.  The TSV columns are the common square
temperature upper bound in keV, microscopic clip, and a rounded-down bound on
the clipped expectation in units of 10^-22 m³/s. The two temperatures vary
independently from 15 to the upper bound. This uses the N-256 empirical kernel,
parent plateau E0 <= 199 keV, and the response's own relativistic enclosures.
"""

from fractions import Fraction as Q
from math import isqrt
from operator import mul

from collisional_thermal_burn import exp_minus_lower, response_lower
from narrow_burn_clock import sqrt_floor


PARENT_LIMIT = 199  # integrate only whole 1 keV panels starting at zero
REL_PER_KEV = 8
SCALE = 10**9
ROOT_SCALE = 10**7
TEMP_MIN, TEMP_MAX = 15, 62
BAND_ENDS = (27, 39, 51, 62)
CAPS = (3, 4, 5, 6, 7, 8, 10)


def floor_int(x):
    return x.numerator // x.denominator


def mass_tables():
    """Lower Jüttner probability on each parent panel throughout each θ tile."""
    # From N-256, K(p)<=E0(p), and the Jüttner/Gaussian partition ratio is
    # <= 1+15a/8+15a²/16, a=θ/(mc²). Both rest energies exceed 1.8e6 keV.
    a = Q(TEMP_MAX, 1_800_000)
    partition_upper = 1 + Q(15, 8)*a + Q(15, 16)*a**2
    assert Q('1.128')**2 * Q(22, 7) < 4  # 1.128 < 2/sqrt(pi)
    roots = [sqrt_floor(Q(i), ROOT_SCALE) for i in range(PARENT_LIMIT + 1)]
    sqrt_integrals = [
        Q(2, 3)*((i+1)*roots[i+1] - i*(roots[i] + Q(1, ROOT_SCALE)))
        for i in range(PARENT_LIMIT)
    ]
    assert min(sqrt_integrals) > 0
    point_rows = []
    for theta in range(TEMP_MIN, TEMP_MAX+1):
        root_upper = sqrt_floor(Q(theta), ROOT_SCALE) + Q(1, ROOT_SCALE)
        factor = Q('1.128') / (theta * root_upper * partition_upper)
        row = []
        for i, integral in enumerate(sqrt_integrals):
            # e^(-E/θ) >= e^(-(i+1)/θ) across the parent-energy panel.
            row.append(floor_int(SCALE * factor * integral * exp_minus_lower(Q(i+1, theta))))
        point_rows.append(row)
    # θ^(-3/2) exp(-E_hi/θ) has a single maximum, hence a minimum at an endpoint.
    rows = [[min(x, y) for x, y in zip(left, right)]
            for left, right in zip(point_rows, point_rows[1:])]
    assert all(0 < sum(row) <= SCALE for row in rows)
    return rows


def mass_fraction_roots():
    """Integer outward enclosures for ROOT_SCALE * sqrt(a E0_D), sqrt(b E0_T)."""
    # The measured rest-energy intervals are those of N-242, in MeV.
    md0, md1 = Q('1875.61294'), Q('1875.61295')
    mt0, mt1 = Q('2808.92112'), Q('2808.92115')
    a0, a1 = mt0/(md1+mt0), mt1/(md0+mt1)
    b0, b1 = 1-a1, 1-a0

    def root_tables(low, high):
        lower = [isqrt(floor_int(low * i * ROOT_SCALE**2)) for i in range(PARENT_LIMIT+1)]
        upper = [isqrt(floor_int(high * i * ROOT_SCALE**2)) + 1 for i in range(PARENT_LIMIT+1)]
        return lower, upper

    return root_tables(a0, a1), root_tables(b0, b1)


def angular_panels():
    """Common relative-energy panels and upper angular Jacobian denominator."""
    (dlo, dhi), (tlo, thi) = mass_fraction_roots()
    rr = ROOT_SCALE**2
    result = []
    for d in range(PARENT_LIMIT):
        row = []
        for t in range(PARENT_LIMIT):
            # Write D=sqrt(a E0_D), T=sqrt(b E0_T). For isotropic independent
            # momenta, E=D²+T²-2DT cosγ is uniform on [(D-T)²,(D+T)²],
            # with density 1/(4DT). Intersect these ranges over the rectangle.
            # The zero-momentum planes are of measure zero.
            diff = max(abs(dlo[d]-thi[t+1]), abs(dhi[d+1]-tlo[t]))
            start = max(10*REL_PER_KEV, -(-(REL_PER_KEV * diff**2) // rr))
            end = min(80*REL_PER_KEV, REL_PER_KEV * (dlo[d]+tlo[t])**2 // rr)
            jacobian_denom = 4 * dhi[d+1] * thi[t+1]
            row.append((start, end, jacobian_denom))
        result.append(row)
    return result


def responses():
    """Cumulative downward-rounded panel responses for each microscopic cap."""
    sums = {cap: [0]*(10*REL_PER_KEV + 1) for cap in CAPS}
    for j in range(10*REL_PER_KEV, 80*REL_PER_KEV):
        lower = floor_int(SCALE * response_lower(Q(j, REL_PER_KEV), Q(j+1, REL_PER_KEV)))
        assert 0 <= lower <= 10*SCALE
        for cap in CAPS:
            sums[cap].append(sums[cap][-1] + min(cap*SCALE, lower))
    return sums


def rate_tables():
    """Return {(temperature upper limit, cap): exact rational lower bound}."""
    mass = mass_tables()
    panels = angular_panels()
    lower = {}
    for cap, prefix in responses().items():
        kernel = [
            [(prefix[right]-prefix[left])*ROOT_SCALE**2 // (REL_PER_KEV*denom)
             if left < right else 0 for left, right, denom in row]
            for row in panels
        ]
        assert all(0 <= min(row) and max(row) <= cap*SCALE for row in kernel)
        # Multiply the two independent parent probability tables by the
        # angle-integrated response. All three nonnegative factors use SCALE.
        tritium_integrals = [[sum(map(mul, row, weights)) for row in kernel]
                             for weights in mass]
        rates = [[sum(map(mul, weights, integrals)) for integrals in tritium_integrals]
                 for weights in mass]
        for stop in BAND_ENDS:
            n = stop-TEMP_MIN
            minimum = min(min(row[:n]) for row in rates[:n])
            lower[stop, cap] = Q(minimum // (SCALE**3 // 10**6), 10**6)
    return lower


if __name__ == '__main__':
    table = rate_tables()
    # A small human-readable certificate across the entire temperature square.
    floors = ('0.893790', '1.076980', '1.232870', '1.367171',
              '1.483653', '1.584962', '1.749302')
    for cap, claimed in zip(CAPS, floors):
        assert table[TEMP_MAX, cap] > Q(claimed)
        assert table[TEMP_MAX, cap] - 2 * cap * Q('0.04') > 0
    print('theta_max_keV\tclip_1e-22\tlower_1e-22')
    for stop in BAND_ENDS:
        for cap in CAPS:
            print(f'{stop}\t{cap}\t{table[stop, cap]}')
