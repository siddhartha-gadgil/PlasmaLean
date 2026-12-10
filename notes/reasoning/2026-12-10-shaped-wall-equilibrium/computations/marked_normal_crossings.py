"""Certify two independent pairs of surface normals on each N-220 mark."""

import sys
from fractions import Fraction
from math import isqrt

sys.dont_write_bytecode = True
from shell_pressure_rank import box, fp, radial, radius


def sine(x):
    value = box(1) - x.square()
    assert value.lo > 0
    return fp.Interval(isqrt(value.lo * fp.SCALE), isqrt(value.hi * fp.SCALE) + 1)


def values(coefficients, x):
    """G, G_theta, G_s at theta=0, x=cos(s) and sin(s)>0."""
    cosines = [box(1), x]
    sines = [box(0), sine(x)]
    for _ in range(2, 27):
        cosines.append(box(2) * x * cosines[-1] - cosines[-2])
        sines.append(box(2) * x * sines[-1] - sines[-2])
    height, poloidal, axial = box(0), box(0), box(0)
    for (j, n), a in coefficients.items():
        height += a * cosines[n]
        poloidal += box(j) * a * sines[n]
        axial -= box(n) * a * sines[n]
    return height, poloidal, axial


def enclose_root(coefficients, center):
    low, high = (Fraction(center + shift, 10**8) for shift in (-10, 10))
    left = values(coefficients, box(low))[0]
    right = values(coefficients, box(high))[0]
    assert (left * right).hi < 0
    _, a, b = values(coefficients, box(low, high))
    assert b.magnitude_lower() > 0
    return a, b


def main():
    packet, _ = fp.device_coefficients()
    for label, base, denominator, centers, det_floor, first_cap in (
        ("inner", 4727775906, 8, (-5947431, -25329619), 600000000, 110000),
        ("outer", 5216421740, 2, (-5848933, -24612345), 3000000000, 240000),
    ):
        a = radius(packet, base, denominator)
        field = {mode: v * radial(*mode, a)[1] / box(mode[1]) for mode, v in packet.items()}
        (u, v), (w, z) = (enclose_root(field, center) for center in centers)
        det = u*z - v*w
        assert det.lo > det_floor * fp.SCALE
        assert u.magnitude_upper() + w.magnitude_upper() < first_cap * fp.SCALE
        assert v.magnitude_upper() + z.magnitude_upper() < 2300000 * fp.SCALE
        print(f"{label}: determinant > {det_floor}; first column sum < {first_cap}")


if __name__ == "__main__":
    main()
