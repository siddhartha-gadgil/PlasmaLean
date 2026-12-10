"""Enclose the radial and angular acceleration of the actual N-220 packet.

The angle is theta=pi/2. The phase s is given in integer multiples of pi/4.
The reported components are f_rs and f_{theta s}/r on each limiting circle.
"""

import sys
from fractions import Fraction

sys.dont_write_bytecode = True
from shell_pressure_rank import box, fp, radial, radius


def curvature(packet, a, phase):
    root = box(Fraction(707106781, 10**9), Fraction(707106782, 10**9))
    assert 2 * root.lo**2 < fp.SCALE**2 < 2 * root.hi**2 and root.lo > 0
    cosine = [box(1), root, box(0), box(0)-root, box(-1), box(0)-root, box(0), root]
    normal = box(0)
    tangent = box(0)
    for (j, n), coefficient in packet.items():
        angle = 2*j - n*phase
        u, du = radial(j, n, a)
        normal += box(-n) * coefficient * du * cosine[angle % 8]
        tangent += box(j*n) * coefficient * u * cosine[(2-angle) % 8] / a
    return normal, tangent


def main():
    packet, _ = fp.device_coefficients()
    for name, lower, winding, bounds in [
        ("inner", 4727775906, 8, (87776, -2437128, -13294906)),
        ("outer", 5216421740, 2, (281038, -6057831, -30171120)),
    ]:
        a = radius(packet, lower, winding)
        for phase, lo in zip((1, 2, 6), bounds):
            normal, tangent = curvature(packet, a, phase)
            assert lo * fp.SCALE < normal.lo <= normal.hi < (lo + 1) * fp.SCALE
            if phase in (2, 6):
                assert tangent.lo == tangent.hi == 0
            print(name, "s =", phase, "* pi/4, normal in", (lo, lo+1),
                  "angular component zero" if tangent.hi == tangent.lo == 0 else "")


if __name__ == "__main__":
    main()
