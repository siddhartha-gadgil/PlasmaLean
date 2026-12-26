"""Check branch data for the marked Lopez action curve using exact rationals."""

from pathlib import Path
import sys
import sympy as sp

earlier = Path(__file__).resolve().parents[2] / "2026-12-09-conceptual-stellarator-design"
sys.path.insert(0, str(earlier / "computations"))
from lopez_mirror import squared_speed


def main():
    t, h = sp.symbols("t h", real=True)
    speed_sq = squared_speed(t, sp.Rational(2, 5), sp.Rational(1, 50))
    q = (1 + t**2)**2
    a = sp.Poly(sp.cancel(q**2 * speed_sq), t, domain=sp.QQ)
    assert a.degree() == 8 and a.gcd(a.diff()).degree() == 0
    assert a.gcd(sp.Poly(1 + t**2, t)).degree() == 0
    assert a.count_roots(-sp.oo, sp.oo) == 0 and a.LC() > 0
    branch = h**2 * a.as_expr() - q**2
    mirrors = sp.Poly(branch.subs(h, 2), t)
    assert mirrors.degree() == 8 and mirrors.gcd(mirrors.diff()).degree() == 0
    assert mirrors.count_roots(-sp.oo, sp.oo) == 2
    factors = sp.factor_list(sp.discriminant(branch, t), h)[1]
    assert [(sp.degree(f, h), m) for f, m in factors] == [(1, 12), (16, 1)]
    critical = sp.Poly(factors[1][0], h)
    lo, hi = sp.Rational(13, 10), sp.Rational(28, 5)
    assert critical.count_roots(0, sp.oo) == 2
    assert critical.count_roots(0, lo) == critical.count_roots(hi, sp.oo) == 1
    assert critical.count_roots(lo, hi) == 0
    print("Base cover: eight simple zeros, four double poles, genus 3.")
    print("Mirror cover: sixteen odd branch points, genus 13, odd compact rank 20.")
    print("Two real mirrors at height 2, same well throughout [13/10, 28/5].")
    # A leading coefficient vanishes at a regular passage through t=infinity.
    assert lo**2 < 1/a.LC() < hi**2
    print("The turning point at chart infinity is inside this regular interval.")


if __name__ == "__main__":
    main()
