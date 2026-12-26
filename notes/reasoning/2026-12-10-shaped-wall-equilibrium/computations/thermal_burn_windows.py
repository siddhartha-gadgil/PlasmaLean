"""Verify the thermal shell weights and kinematic rounding with rational arithmetic."""
from fractions import Fraction as F
from math import factorial


def exp_upper(x):
    """Taylor through n=32 with the geometric upper bound on the tail."""
    term = F(1)
    total = term
    for n in range(1, 33):
        term *= x / n
        total += term
    assert 0 <= x < 34
    return total + term * x / 33 / (1 - x / 34)


def shell_weight(parts):
    lower = F(0)
    for lo, hi, root in parts:
        a, b, r = map(F, (lo, hi, root))
        assert r * r <= a < b
        lower += (b - a) * r / exp_upper(b)
    return F("1.12") * lower


mass = {"D": (F("3.34358e-27"), F("3.34359e-27")),
        "T": (F("5.00735e-27"), F("5.00736e-27"))}
spectra = {
    (10, "D"): [(".90", "1.50", ".94"), ("1.50", "2.10", "1.22")],
    (10, "T"): [("1.30", "1.80", "1.14"), ("1.80", "2.40", "1.34"), ("2.40", "3.20", "1.54")],
    (15, "D"): [(".60", "1.00", ".77"), ("1.00", "1.45", "1")],
    (15, "T"): [(".88", "1.40", ".93"), ("1.40", "2.10", "1.18")],
}
joule = F("1.602176634e-16")
light = F(299792458)
for (temperature, species), parts in spectra.items():
    lo, hi = mass[species]
    v2_lo = 2 * F(parts[0][0]) * temperature * joule / hi
    v2_hi = 2 * F(parts[-1][1]) * temperature * joule / lo
    assert F(".90e6") ** 2 < v2_lo / (1 + v2_lo / light**2)
    assert v2_hi < F("1.45e6") ** 2
    assert shell_weight(parts) > F(".20")

# A lower bound on the initial half trace per ion at 15 keV after cutoff.
# x >= 3.9 uses x^(3/2) <= 3.9^(3/2) exp(1.5 (x-3.9)/3.9).
a = F("3.9")
assert F("7.71") ** 2 > a**3
exp_lower = sum((a**n / factorial(n) for n in range(17)), F(0))
tail = F("1.13") * F("7.71") / exp_lower / (1 - F("1.5") / a)
assert 15 * (F("1.5") - tail) / F("1.00004") > 18
assert 1 + 2 * 60 * joule / (mass["D"][0] * light**2) < F("1.00004") ** 2

# Relative speed and centre-of-mass energy on the chosen angular subinterval.
mu_lo = 1 / (1 / mass["D"][0] + 1 / mass["T"][0])
mu_hi = 1 / (1 / mass["D"][1] + 1 / mass["T"][1])
assert mu_lo * F("1.56e6")**2 / (2 * F("1.00001") * joule) > F("14.6")
assert F("1.0001") * mu_hi * F("1.78e6")**2 / (2 * joule) < 31
assert F("1.56e6")**2 - F("1.45e6")**4 / light**2 > F("1.55e6")**2
assert (F("1.78")**2 - F("1.56")**2) / (4 * F("1.45")**2) > F(".087")
print("Thermal speed, Gaussian weights, half trace and reaction-angle checks passed.")
