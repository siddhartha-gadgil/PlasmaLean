"""Uniform pole test for the core of Sections 13-15 of the period-rigidity note (untrusted CAS).

Setting: Phi0 = H0 S^{-(2L+1)/2} with H0 the axisymmetric harmonic of degree L (about z), and the
variation Psi = F S^{-(2d+1)/2}, d = L + j, F harmonic of degree d and azimuthal mode k >= 1. The
linearized rank numerator N1 (the tau-linear part of detV, as in LinearizedBridge.rankLin_BV) is a
mode-k homogeneous polynomial, N1 = w^k G(w wb, z) with w = x + iy, wb = x - iy.

Pole-jet calculus: a homogeneous polynomial f of degree D and mode mu is w^mu z^(D-mu) phi(u),
u = w wb / z^2, and phi(u) = f(w=1, wb=u, z=1). Products multiply phi; the derivative rules are
  d_wb: (D-1, mu+1, phi'),  d_w: (D-1, mu-1, mu phi + u phi'),  d_z: (D-1, mu, (D-mu) phi - 2u phi'),
by Euler's identity and the mode identity w f_w - wb f_wb = mu f. Everything is computed with
L, j, k symbolic (sparse polynomials over QQ), truncated mod u^T. The tau-part carries degree
D - j and mode mu + k. The final c0 = G(0,1) and c1 (next coefficient) are polynomials in (L,j,k).

Result (T = 6, also T = 5, 7): up to a nonzero constant and the normalization prod (k+i),
  c0 = L k (L+1)^8 (L+2)^2 (2L+2j+2-Lk) * B,  B = (k-1)(L^2 k - 4Lj + 4L) + 4j(j-1),
B > 0 for k >= 2 (discriminant 1 - L(L+2)(k-1) < 0 in j) and B = 4j(j-1) for k = 1; and on the
family L(k-2) = 2j+2 the next coefficient c1 is a constant times L^2 k^2 (L+1)^8 (L+2)^3
prod(k+i) times a polynomial with positive coefficients. Hence N1 = 0 forces (j, k) = (1, 1).
Usage: python pole_jet.py [T]   (about a minute for T = 6)."""
# Symbolic pole-jet calculus: a homogeneous function of degree D and mode mu, restricted to a
# neighbourhood of the isotropic plane wb = 0, is w^mu z^(D-mu) phi(u), u = w wb / z^2, phi mod u^T.
# Dual part (coefficient of tau) has the same degree and mode mu + k.
import sympy as sp, sys
R, L, j, k = sp.ring('L,j,k', sp.QQ)
T = int(sys.argv[1]) if len(sys.argv) > 1 else 6

class J:
    def __init__(s, D, mu, a, b=None):
        s.D, s.mu = R(D), R(mu)
        s.a = [R(c) for c in a] + [R(0)] * (T - len(a))
        s.b = [R(c) for c in (b or [])] + [R(0)] * (T - len(b or []))
        s.a, s.b = s.a[:T], s.b[:T]
def conv(p, q): return [sum(p[i] * q[n - i] for i in range(n + 1)) for n in range(T)]
def mul(f, g):
    return J(f.D + g.D, f.mu + g.mu, conv(f.a, g.a),
             [x + y for x, y in zip(conv(f.a, g.b), conv(f.b, g.a))])
def chk(f, g):
    assert f.D == g.D and f.mu == g.mu, (f.D, g.D, f.mu, g.mu)
def add(f, g):
    chk(f, g); return J(f.D, f.mu, [x + y for x, y in zip(f.a, g.a)], [x + y for x, y in zip(f.b, g.b)])
def scal(c, f): return J(f.D, f.mu, [c * x for x in f.a], [c * x for x in f.b])
def der(p): return [(n + 1) * p[n + 1] for n in range(T - 1)] + [0]
def dwb(f): return J(f.D - 1, f.mu + 1, der(f.a), der(f.b))
def dw(f):
    g = lambda p, m: [m * p[n] + n * p[n] for n in range(T)]
    return J(f.D - 1, f.mu - 1, g(f.a, f.mu), g(f.b, f.mu + k))
def dz(f):
    g = lambda p, D, m: [(D - m) * p[n] - 2 * n * p[n] for n in range(T)]
    return J(f.D - 1, f.mu, g(f.a, f.D, f.mu), g(f.b, f.D - j, f.mu + k))
# vectors in (+, -, z) components; grad: (2 d_wb, 2 d_w, d_z)
def grad(f): return [scal(2, dwb(f)), scal(2, dw(f)), dz(f)]
def dot(V, W): return add(scal(sp.Rational(1, 2), add(mul(V[0], W[1]), mul(V[1], W[0]))), mul(V[2], W[2]))
S = J(2, 0, [1, 1])
Xv = [J(1, 1, [1]), J(1, -1, [0, 1]), J(1, 0, [1])]
def hgrad(e, F):
    G = grad(F)
    return [add(mul(S, G[i]), scal(-1, mul(scal(e, F), Xv[i]))) for i in range(3)]
def cross(a, b):
    # in (+,-,z) coordinates with det_xyz = det_pmz / (-2i): use explicit cofactor form for det
    return None
def det3(a, b, c):
    t = add(add(mul(a[0], add(mul(b[1], c[2]), scal(-1, mul(b[2], c[1])))),
                scal(-1, mul(a[1], add(mul(b[0], c[2]), scal(-1, mul(b[2], c[0])))))),
            mul(a[2], add(mul(b[0], c[1]), scal(-1, mul(b[1], c[0])))))
    return t  # true det = t / (-2i)
def harm(D, mu, b=False):
    a = [sp.Integer(1)]
    for m in range(T - 1):
        a.append(-(D - mu - 2 * m) * (D - mu - 2 * m - 1) * a[m] * sp.QQ(1, 4 * (m + 1)))
    # a_m above omits the factor 1/prod_{i<=m}(mu+i); restore it by scaling with prod_{i=m+1}^{T}(mu+i)
    P = [R(1)] * T
    for m in range(T):
        for i in range(m + 1, T + 1): P[m] = P[m] * (mu + i)
    a = [a[m] * P[m] for m in range(T)]
    return J(D + j, 0, [0] * T, a) if b else J(D, mu, a)
d = L + j; E = 2 * d + 3
H0 = harm(L, 0); F = harm(d, k, True)
# check harmonic
lap = add(scal(4, dw(dwb(H0))), dz(dz(H0))); assert all(c == 0 for c in lap.a[:T - 1])
lapF = add(scal(4, dw(dwb(F))), dz(dz(F))); assert all(c == 0 for c in lapF.b[:T - 1])
def binj(i):
    r = R(1)
    for t in range(i): r = r * (j - t)
    return r * sp.QQ(1, int(sp.factorial(i)))
Sj = J(2 * j, 0, [binj(i) for i in range(T)])
V0 = hgrad(2 * L + 1, H0); V1 = hgrad(2 * d + 1, F)
V = [J(V1[i].D, V1[i].mu, mul(Sj, V0[i]).a, V1[i].b) for i in range(3)]
for i in range(3): chk(mul(Sj, V0[i]), V1[i])  # dual part degree = base degree - j
q = dot(V, V); print('q', q.D, q.mu, flush=True)
p = dot(V, hgrad(2 * E, q)); print('p', p.D, p.mu, flush=True)
w = dot(V, hgrad(3 * E + 2, p)); print('w', w.D, w.mu, flush=True)
Dt = det3(hgrad(2 * E, q), hgrad(3 * E + 2, p), hgrad(4 * E + 4, w))
print('det', Dt.D, Dt.mu)
print('zeroth', Dt.a[0])
c = Dt.b[0]; print('terms', len(c.terms())); cf = sp.factor(c.as_expr()); print('N1 pole coeff', cf, flush=True)

for t in [(1, 1, 1), (2, 1, 1), (1, 1, 2), (1, 2, 1), (2, 2, 3), (3, 1, 2)]:
    print(t, c(*t))
c1 = Dt.b[1]; print('c1 terms', len(c1.terms()), flush=True)
c1e = c1.as_expr(); Ls, js, ks = sp.symbols('L j k')
sub = sp.factor(c1e.subs(js, (Ls * ks - 2 * Ls - 2) / 2))
print('c1 on exceptional surface', sub, flush=True)
print('c0 check', sp.factor(c.as_expr()))
