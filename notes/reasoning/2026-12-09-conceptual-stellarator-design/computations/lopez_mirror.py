"""Reproduce a single López field-line calculation in exact rational arithmetic.

Coordinate map from arXiv:2610.29921v1, equations (10)–(14). SymPy is used
for polynomial arithmetic and Sturm root counts. Run with Python and SymPy.
"""

import sympy as sp


def squared_speed(t, sigma, beta):
    lam = sigma**2
    u = sigma * (1 - t**2) / (1 + t**2)
    v = sigma * 2 * t / (1 + t**2)
    zeta = u + sp.I * v
    normal = sp.Matrix([2 * u, 2 * v, lam - 1]) / (1 + lam)
    null_vector = sp.Matrix([1 - zeta**2, sp.I * (1 + zeta**2), 2 * zeta])
    offset = 2 * zeta**2 + 2 * sp.I * zeta**3
    kappa = 4 * lam * u * (1 - v) / (1 + lam)**2
    point = (sp.re(offset) * sp.re(null_vector)
             + sp.im(offset) * sp.im(null_vector)) / (1 + lam)**2
    point += (beta - kappa) * normal
    velocity = point.applyfunc(lambda x: sp.cancel((1 + t**2) * sp.diff(sp.cancel(x), t) / 2))
    return sp.factor(velocity.dot(velocity))


def mirror_polynomial(t, speed_sq, height):
    numerator, _ = sp.cancel(height**2 * speed_sq - 1).as_numer_denom()
    return sp.Poly(numerator, t)


def signs_at_infinity(polynomial, direction):
    return [sp.sign(term.LC()) * direction**term.degree() for term in polynomial.sturm()]


if __name__ == "__main__":
    t = sp.Symbol("t", real=True)
    speed_sq = squared_speed(t, sp.Rational(2, 5), sp.Rational(1, 50))
    print("P(t) =", speed_sq)
    print("P(0), P(1), P(-1), P(infinity):",
          [speed_sq.subs(t, x) for x in (0, 1, -1)], sp.limit(speed_sq, t, sp.oo))
    h = sp.Integer(2)
    equation = mirror_polynomial(t, speed_sq, h)
    assert equation.count_roots(-sp.oo, sp.oo) == 2
    assert equation.gcd(equation.diff()).degree() == 0
    assert speed_sq.subs(t, -1) > 1 / h**2 > sp.limit(speed_sq, t, sp.oo)
    print("Single regular well at beta = 1/50, h = 2.")

    h = sp.Rational(9, 7)
    for beta, expected in ((sp.Rational(3, 50), 2), (-sp.Rational(1, 50), 0)):
        lam = sp.Rational(4, 25)
        label = 900 * (lam - sp.Rational(3, 20))**2 + 100 * (beta - sp.Rational(1, 50))**2
        assert label == sp.Rational(1, 4)
        speed_sq = squared_speed(t, sp.Rational(2, 5), beta)
        equation = mirror_polynomial(t, speed_sq, h)
        assert equation.count_roots(-sp.oo, sp.oo) == expected
        assert equation.gcd(equation.diff()).degree() == 0
        assert sp.limit(speed_sq, t, sp.oo) < 1 / h**2
        if expected:
            assert speed_sq.subs(t, -sp.Rational(13, 14)) > 1 / h**2
        print("Q =", label, "beta =", beta, "h =", h, "mirrors =", expected)
        print("Sturm signs at minus and plus infinity:",
              signs_at_infinity(equation, -1), signs_at_infinity(equation, 1))
