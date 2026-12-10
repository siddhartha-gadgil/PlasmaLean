"""Certify the shell-rank determinant on the full N-220 marked radius band."""

import sys
from fractions import Fraction as Q
from functools import lru_cache
sys.dont_write_bytecode = True
import shell_pressure_rank as s

S = s.fp.SCALE
B = s.box
Iv = s.fp.Interval
parts = 512
modes = [(1, 1), (1, 15), (2, 2)]

@lru_cache(maxsize=None)
def grid_derivative(j, n, i):
    return s.radial(j, n, B(Q(i,2048)))[1]

def rows_over_outer_radius(a, j, n, use_grid=False):
    ua, da = s.radial(j, n, a)
    total = B(0)
    for k in range(parts):
        y = B(Q(k, parts), Q(k+1, parts))
        br = a + y*(B(1)-a)
        br = Iv(br.lo, min(S, br.hi))
        if use_grid:
            left = br.lo*2048//S
            right = -((-br.hi*2048)//S)
            # U' is nondecreasing termwise (j=1,2).
            db = Iv(grid_derivative(j,n,left).lo, grid_derivative(j,n,right).hi)
        else:
            _, db = s.radial(j, n, br)
        g = ua.square()*(B(n*n)+B(j*j)/br.square())/(br*db.square())
        if k:
            prev = total / B(k)
            end = (total+g) / B(k+1)
            mean = Iv(min(prev.lo, end.lo), max(prev.hi, end.hi))
        else:
            mean = g
        total += g
        C = B(Q(-j,n))*(a+br)/(a.square()*br.square()*mean)
        z = B(Q(-j,n))/a.square() - C*ua/(a*da)
        yield (B(-2*n), B(j)/a.square()-B(n)*z,
               B(2*j)*z/a.square()-B(2)*da/(B(n)*a.square()*a*ua))


if __name__ == "__main__":
    packet, _ = s.fp.device_coefficients()
    for mode in modes:
        assert packet[mode].magnitude_lower() > 0
    for lower, divisor, limits in [(4727775906,8,(1323,2618)), (5216421740,2,(884,1586))]:
        a = s.radius(packet, lower, divisor)
        ranges = [s.determinant(rows) for rows in
                  zip(*(rows_over_outer_radius(a,j,n) for j,n in modes))]
        assert len(ranges) == parts
        lo, hi = min(x.lo for x in ranges), max(x.hi for x in ranges)
        assert limits[0]*S < lo <= hi < limits[1]*S
        print(divisor, lo//S, -((-hi)//S))

    for left, right, limits in [(240,248,(163,4219)),(248,264,(235,3514)),
                                (264,272,(291,2485))]:
        # The middle block spans the space between the original twist collars.
        bounds = []
        for i in range(left, right):
            a = B(Q(i,512), Q(i+1,512))
            bounds.extend(s.determinant(rows) for rows in
                          zip(*(rows_over_outer_radius(a,j,n,True) for j,n in modes)))
        assert len(bounds) == parts*(right-left)
        lo, hi = min(x.lo for x in bounds), max(x.hi for x in bounds)
        assert limits[0]*S < lo <= hi < limits[1]*S
        print((left,right), lo//S, -((-hi)//S))
