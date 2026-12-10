"""Lower quadrature for the clipped D–T response of a 15 keV thermal pair."""

from fractions import Fraction as Q

from narrow_burn_clock import BG, C, KEV, MU, ceil_at, sqrt_floor


def floor_at(x, scale):
    return Q((x * scale).__floor__(), scale)


def exp_minus_lower(x):
    """A geometric bound on the omitted positive Taylor terms of exp(x)."""
    assert 0 <= x < 40
    term = total = Q(1)
    for j in range(1, 41):
        term *= x / j
        total += term
    tail = term * x / 41 / (1 - x / 42)
    return floor_at(1 / (total + tail), 10**12)


def exp_minus_upper(x):
    term = total = Q(1)
    for j in range(1, 36):
        term *= x / j
        total += term
    return ceil_at(1 / total, 10**12)


def response_lower(lo, hi):
    """Bosch–Hale positive numerator and a signed denominator on one panel."""
    a = Q(".996") * lo
    b = Q("1.004") * hi
    assert 9 <= a <= b <= 81
    denom = 1 + Q("63.8") * b - Q(".995") * a**2 + Q(".00006981") * b**3 + Q(".0001728") * b**4
    denom_min = 1 + Q("63.8") * a - Q(".995") * b**2 + Q(".00006981") * a**3 + Q(".0001728") * a**4
    assert denom_min > 0
    num = 69270 + 745400000 * a + 2050000 * a**2 + 52002 * a**3
    exponent = ceil_at(BG / sqrt_floor(a, 10**6), 10**6)
    barn = num * exp_minus_lower(exponent) / (1000 * b * denom)
    speed = Q(".997") * sqrt_floor(2 * KEV * lo / MU, 10**3) / 10**6
    return min(Q(10), barn * speed)


def response_upper(lo, hi):
    a, b = Q(".996") * lo, Q("1.004") * hi
    num = 69270 + 745400000 * b + 2050000 * b**2 + 52002 * b**3
    denom = 1 + Q("63.8") * a - Q(".995") * b**2 + Q(".00006981") * a**3 + Q(".0001728") * a**4
    assert denom > 0
    root_upper = sqrt_floor(b, 10**6) + Q(1, 10**6)
    barn = num * exp_minus_upper(floor_at(BG / root_upper, 10**6)) / (1000 * a * denom)
    speed = Q("1.001") * (sqrt_floor(2 * KEV * hi / Q("2.001e-27"), 10**3) + Q(".001")) / 10**6
    return barn * speed


def check():
    # In the central set both classical momentum energies are <= 200 keV.
    m = Q("3.34e-27")
    umax = Q(4400000)
    assert 2 * KEV * 200 < m * umax**2 and umax / C < Q(".015")
    # v = u/sqrt(1+u²/c²). Individual classical-to-actual speed error <= u³/(2c²).
    assert umax**3 / C**2 < 950
    gmin = Q(1260000)
    assert 2 * KEV * 10 / MU > gmin**2
    assert 950 / gmin < Q(".0008")
    # vD × vT = (vD - vT) × vT. The square-root difference in gamma_rel is
    # Lipschitz on the physical speed ball, in velocity units scaled by c.
    assert (1-Q(".0008"))**2 * (1-Q(".015")**2) > Q(".997")**2
    assert (1+Q(".0008"))**2 / (1-Q(".015")**2)**2 < Q("1.004")
    # gamma_rel-1 < 0.001 on that ball; mu/M <= 1/4. Rationalization costs <1.001.
    assert (1+Q(".015")**2)/(1-Q(".015")**2) < Q("1.001")
    assert (1-Q(".0008"))**2/Q("1.001") > Q(".996")
    assert Q("1.128")**2 * Q(22, 7) < 4
    total = Q(0)
    for j in range(10 * 8, 80 * 8):
        lo, hi = Q(j, 8), Q(j + 1, 8)
        density = Q("1.128") * sqrt_floor(lo / 15, 10**6) * exp_minus_lower(hi / 15) / 15
        total += floor_at((hi - lo) * density * response_lower(lo, hi), 10**9)
    # A smooth incident acceptance is one through 199 keV and zero from 200.
    # Each classical momentum-energy gamma tail above 199 keV is < 1e-5.
    x = Q(199, 15)
    term = partial = Q(1)
    for j in range(1, 31):
        term *= x / j
        partial += term
    assert Q("1.13")**2 * Q("3.14") > 4
    assert Q("1.13") * (x + 1) / (sqrt_floor(x, 10**6) * partial) < Q(1, 100000)
    # Each normalized Maxwell–Jüttner law dominates the Gaussian divided by 1.00002.
    a = Q(15, 1800000)
    assert 1 + Q(15, 8) * a + Q(15, 16) * a**2 < Q("1.00002")
    average = (total - 10 * 2 * Q(1, 100000)) / Q("1.00002")**2
    assert average > Q("2.10")
    # Reverse comparison on the occupied part of the smooth fit.
    assert Q("3.34") * Q("5.00") / (Q("3.34") + Q("5.00")) > Q("2.001")
    assert 950**2 < Q(".001")**2 * 2 * KEV * 7 / MU
    assert (1 + Q(".001"))**2 / (1 - Q(".015")**2)**2 < Q("1.004")
    assert (1 - Q(".001"))**2 / Q("1.001") > Q(".996")
    assert Q("1.004") * 7 < 8 and Q(".996") * 92 > 90
    assert 200**2 / Q(2 * 1800000 * 15) < Q(".00075")
    assert 1 / (1 - Q(".00075")) < Q("1.001")
    upper = Q(0)
    for j in range(7 * 8, 92 * 8):
        lo, hi = Q(j, 8), Q(j + 1, 8)
        density = Q("1.13") * (sqrt_floor(hi / 15, 10**6) + Q(1, 10**6)) * exp_minus_upper(lo / 15) / 15
        upper += ceil_at((hi - lo) * density * response_upper(lo, hi), 10**9)
    upper *= Q("1.001")**2
    assert upper < Q("3.25")
    return floor_at(average, 10**6), ceil_at(upper, 10**6)


if __name__ == "__main__":
    low, high = check()
    print("Clipped lower and total upper response (1e-22 m³/s):", low, high)
