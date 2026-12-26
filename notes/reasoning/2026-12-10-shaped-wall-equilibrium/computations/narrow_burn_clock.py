"""Upper D–T angular-rate and neutron-decay certificates. Python standard library."""

from fractions import Fraction as Q
from math import isqrt


def sqrt_floor(x, precision):
    """Round sqrt(x) down to an integer multiple of 1/precision."""
    n = isqrt((x.numerator * precision**2) // x.denominator)
    return Q(n, precision)


def ceil_at(x, precision):
    return Q(-((-x.numerator * precision) // x.denominator), precision)


def exp_lower(x, order):
    """Finite positive Taylor sum for a nonnegative argument."""
    assert x >= 0
    total = term = Q(1)
    for j in range(1, order + 1):
        term *= x / j
        total += term
    return total


C = Q(299792458)
KEV = Q("1.602176634e-16")  # joules per keV
MU = Q("2.005e-27")         # upper reduced mass in kg
BG = Q("34.3827")
U = Q(1210000) / C
assert Q("3.34358379") * Q("5.00735677") / (Q("3.34358379") + Q("5.00735677")) < Q("2.005")
# gamma_D gamma_T (1 + Lip(sqrt(1-|u|²))²) ≤ 1/(1-U²)²
REL_CORRECTION = Q("1.0001")
assert 1 / (1 - U**2)**2 < REL_CORRECTION
assert 31 < BG**2 / 4  # the Gamow factor exp(-BG/sqrt(E))/E is increasing
assert 2 * Q(".00006981") * 31 + 3 * Q(".0001728") * 31**2 < Q(".995")


def sigma_upper(E):
    """Bound in barn on all 0 < incident CM energy ≤ E (keV)."""
    assert 0 < E <= 31
    denominator = 1/E + Q("63.8") - Q(".995")*E + Q(".00006981")*E**2 + Q(".0001728")*E**3
    assert denominator > 0
    # Write the S factor as 69270/Qpoly + (A2+A3 E+A4 E²)/(Qpoly/E).
    # Qpoly≥1, Qpoly/E is decreasing throughout the band.
    s_upper = 69270 + (745400000 + 2050000*E + 52002*E**2) / denominator
    exponent = min(Q(30), sqrt_floor(BG**2 / E, 100000))
    return ceil_at(s_upper / (1000 * E * exp_lower(exponent, 55)), 10**10)


def angular_rate(v0, v1, w0, w1, count=1024):
    """Positive upper quadrature in relative coordinate speed g, SI units."""
    assert 0 < v0 <= v1 <= 1210000 and 0 < w0 <= w1 <= 990000
    step = Q(v1 + w1, count)
    total = Q(0)
    for j in range(1, count + 1):
        lo, hi = (j-1)*step, j*step
        E = REL_CORRECTION * MU * hi**2 / (2*KEV)
        # v_M ≤ g. The isotropic cosine measure transforms to g dg/(2 v w).
        total += (hi**3-lo**3) * sigma_upper(E)
    return Q("1e-28") * total / (6*v0*w0)


def neutron_bounds():
    """Directionwise birth momentum, energy and decay length in both boxes."""
    md, mt = Q("1875.61294"), Q("2808.92112")
    md_hi, mt_hi = Q("1875.61295"), Q("2808.92115")
    ma, mn, mn_hi = Q("3727.37940"), Q("939.56540"), Q("939.56545")
    W_min, W_max = md+mt, md_hi+mt_hi+Q(".031")
    p2_upper = ((W_max**2-(ma+mn)**2) * (W_max**2-(ma-mn_hi)**2)) / (4*W_min**2)
    assert 0 < p2_upper < Q("163.112")**2
    assert mn_hi**2 + p2_upper < Q("953.62")**2
    assert (1-U**2)*Q("1.00001")**2 > 1
    beta = Q("1.00001")*(md_hi*1210000+mt_hi*990000)/(C*W_min)
    assert beta < Q(".003597") and (1-beta**2)*Q("1.00001")**2 > 1
    p_lab = Q("1.00001")*(Q("163.112") + beta*Q("953.62"))
    assert p_lab < Q("166.544")
    assert p_lab**2 < Q("14.65")*(2*mn+Q("14.65"))
    assert 900*p_lab/mn < 160


if __name__ == "__main__":
    neutron_bounds()
    cases = [
        ("stopping-time", (1202000, 1204000, 983000, 984000), "6.78e-23", "9.12", "8.68"),
        ("full narrow family", (1190000, 1210000, 970000, 990000), "7.292e-23", "8.48", "8.07"),
    ]
    for name, box, rate_ceiling, clock, inflated_clock in cases:
        upper = angular_rate(*box)
        cap = Q(rate_ceiling)
        assert upper < cap
        time_min = Q(3, 97)/(Q("5e19")*cap)
        assert time_min > Q(clock)
        assert time_min / Q("1.05") > Q(inflated_clock)
        print(f"{name}: angular average ≤ {float(upper):.7g} m³/s; certified clock > {clock} s")
    # At 8.07 s even the wider model with a 5% upward rate allowance
    # fails the 11.4 MeV heat credit, at the declared 5cT separation.
    assert Q("14.65") < Q("11.4") * exp_lower(Q("8.07") / 32, 5)
    print("Directionwise neutron kinetic energy < 14.65 MeV, lifetime length/c < 160 s.")
