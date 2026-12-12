"""Falsification tests for Sections 11-15 of the period-rigidity note (untrusted).
R(B) at a point depends on the 4-jet of the potential Phi. We compute that jet with sympy
(derivatives of Phi only, evaluated at the point) and do the rest with truncated polynomial
arithmetic in the displacement (dx, dy, dz).
(i)  leading multipoles of degree 2, 3: R vanishes only for axisymmetric ones;
(ii) first-order variation dR/de at e = 0 for Phi0 + e*Phi1, Phi0 = P_l/r^(l+1), Phi1 a multipole
     of degree k with azimuthal frequency m >= 1: the note predicts dR != 0 except translations
     (k = l+1, m = 1)."""
import itertools, math
import sympy as sp
x, y, z = sp.symbols('x y z', real=True)
V = (x, y, z)
D = sp.symbols('dx dy dz')
ORDER = 4
def jet(expr, pt):
    subs = dict(zip(V, pt)); J = 0
    for a in range(ORDER + 1):
        for b in range(ORDER + 1 - a):
            for c in range(ORDER + 1 - a - b):
                d = sp.diff(expr, x, a, y, b, z, c) if (a or b or c) else expr
                coef = sp.N(d.subs(subs), 40) / (math.factorial(a)*math.factorial(b)*math.factorial(c))
                J += coef * D[0]**a * D[1]**b * D[2]**c
    return sp.Poly(J, *D)
def trunc(P, n):
    return sp.Poly(sum(c*sp.prod([g**k for g, k in zip(D, mon)]) for mon, c in P.terms() if sum(mon) <= n) or 0, *D)
def mul(P, Q, n): return trunc(P*Q, n)
def dif(P, i): return P.diff(D[i])
def Rval(J):
    B = [dif(J, i) for i in range(3)]                              # order 3
    q = trunc(sum((mul(b, b, 3) for b in B), sp.Poly(0, *D)), 3)
    p = trunc(sum((mul(B[i], dif(q, i), 2) for i in range(3)), sp.Poly(0, *D)), 2)
    w = trunc(sum((mul(B[i], dif(p, i), 1) for i in range(3)), sp.Poly(0, *D)), 1)
    g = lambda P: [dif(P, i).eval({d: 0 for d in D}) if not dif(P, i).is_zero else 0 for i in range(3)]
    return sp.Matrix([g(q), g(p), g(w)]).det()
r2 = x**2 + y**2 + z**2
def harmonic(k, m, part):
    u = sp.symbols('u')
    Dk = sp.diff(sp.legendre(k, u), u, m)
    # r^(k-m) * P_k^(m)(z/r) is a polynomial in x, y, z (with r^2 = x^2+y^2+z^2)
    poly = sp.expand(sp.Poly(Dk, u).as_expr().subs(u, z/sp.Symbol('r')) * sp.Symbol('r')**(k - m))
    poly = sp.expand(poly).subs(sp.Symbol('r')**2, r2)
    poly = sp.expand(sp.simplify(poly))
    c = sp.expand((x + sp.I*y)**m)
    ang = sp.re(c) if part == 'cos' else sp.im(c)
    return sp.expand(poly*ang)
def multipole(k, m, part): return harmonic(k, m, part) / sp.sqrt(r2)**(2*k + 1)
# sanity: harmonicity
for k, m in [(2, 1), (3, 2)]:
    h = harmonic(k, m, 'cos'); assert sp.simplify(sum(sp.diff(h, v, 2) for v in V)) == 0, (k, m)
pts = [(sp.Rational(3, 7), sp.Rational(-2, 5), sp.Rational(5, 4)), (sp.Rational(1, 2), sp.Rational(1, 3), 2)]
fmt = lambda v: f"{float(v): .3e}"
print("(i) leading multipoles: R at two points")
for k in (2, 3):
    for m in range(0, k + 1):
        for part in (('cos',) if m == 0 else ('cos', 'sin')):
            Phi = multipole(k, m, part)
            print(f"  k={k} m={m} {part}: R =", [fmt(Rval(jet(Phi, p))) for p in pts])
print("(ii) first-order variation dR/de at e=0 around P_l/r^(l+1) (finite difference, e=1e-12 and 2e-12)")
for l in (1, 2):
    Phi0 = multipole(l, 0, 'cos')
    for k in (l + 1, l + 2):
        for m in range(1, k + 1):
            out = []
            for p in pts:
                J0, J1 = jet(Phi0, p), jet(multipole(k, m, 'cos'), p)
                eps = sp.Float('1e-15', 40)
                d1 = (Rval(J0 + eps*J1) - Rval(J0 - eps*J1)) / (2*eps)
                out.append(fmt(d1))
            tag = "  <- translation" if (k == l + 1 and m == 1) else ""
            print(f"  l={l} k={k} m={m}: dR/de =", out, tag)
