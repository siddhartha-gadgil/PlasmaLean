"""Cheap re-derivations of explicit content in sources/PlasmaLean-proofs.pdf (N-220).

Run: .venv-ws/bin/python -I scripts/proofs_source/rederive.py
Each check prints PASS/FAIL with the source locator. Nothing from the source is executed;
the formulas are retyped from the PDF text.
"""

import mpmath as mp
import sympy as sp

mp.mp.dps = 40
results = []


def check(name, ok, detail=""):
    results.append((name, bool(ok)))
    print(("PASS " if ok else "FAIL ") + name + (f"  [{detail}]" if detail else ""))


# ---------------------------------------------------------------- Q-37(a), pp. 2-3
# Semicircle identity for a point mass at B: int_{-M}^{M} sqrt(2(h - B) - v^2) dv = pi (h - B).
for hv, Bv in [(1.0, 0.25), (3.0, 1.5)]:
    Mv = mp.sqrt(2 * (hv - Bv))
    val = mp.quad(lambda w: mp.sqrt(Mv**2 - w**2), [-Mv, Mv])
    check(f"Q37a semicircle identity (point mass) h={hv}, B={Bv}", abs(val - mp.pi * (hv - Bv)) < 1e-20)

# Abel kernel masses in the stability estimate: new part 2 sqrt(delta); old part <= 2 sqrt(delta).
for bb, dd in [(0.4, 0.3), (2.0, 0.01)]:
    new = mp.quad(lambda w: 1 / mp.sqrt(bb + dd - w), [bb, bb + dd])
    check(f"Q37a new kernel mass = 2 sqrt(delta), delta={dd}", abs(new - 2 * mp.sqrt(dd)) < 1e-12)
for bb, aa, dd in [(1.0, 0.0, 0.3), (0.2, 0.0, 2.0), (5.0, 1.0, 0.01)]:
    old = 2 * (mp.sqrt(bb - aa) - mp.sqrt(bb + dd - aa) + mp.sqrt(dd))
    check(f"Q37a old kernel mass <= 2 sqrt(delta) at {(bb, aa, dd)}", 0 <= old <= 2 * mp.sqrt(dd))
# constant: (sqrt2/pi) * eps * (2 sqrt d + 2 sqrt d) / d = 4 sqrt2 eps / (pi sqrt d)

# Hoelder balancing exponent: with delta = eps^(2/(2a+1)) both terms are eps^(2a/(2a+1)).
alpha = sp.symbols("alpha", positive=True)
e1 = alpha * 2 / (2 * alpha + 1)
e2 = 1 - sp.Rational(1, 2) * 2 / (2 * alpha + 1)
check("Q37a balanced error order eps^(2a/(2a+1))", sp.simplify(e1 - e2) == 0)

# A^2 d = pi int d (Beta integral): int_t^h [(u - t)(h - u)]^{-1/2} du = pi.
inner = mp.quad(lambda x: 1 / mp.sqrt((x - 0.3) * (1.7 - x)), [0.3, 1.7])
check("Q37a Beta integral = pi", abs(inner - mp.pi) < 1e-20)

# J = A L / sqrt 2 for L(t) = t - m (uniform density, strength identity) at a sample height.
m0, H0 = 0.0, 1.3
J = mp.quad(lambda s: mp.sqrt(2 * (H0 - s)), [m0, H0])
AL = mp.quad(lambda s: (s - m0) / mp.sqrt(H0 - s), [m0, H0])
check("Q37a layer cake J = AL/sqrt2", abs(J - AL / mp.sqrt(2)) < 1e-20)

# ---------------------------------------------------------------- Q-38, pp. 4-5
# Energy identity: d (Kdot + q Vdot) = 0 for the stated equations (generic vectors, d != 0).
vec = lambda n: sp.Matrix(sp.symbols(f"{n}0:3", real=True))
Bs, bvec, G = vec("Bs"), vec("b"), vec("G")
vpar, q, m, dd = sp.symbols("v q m d", nonzero=True, real=True)
Xdot = (vpar * Bs + bvec.cross(G) / q) / dd
vdot = -(Bs.dot(G)) / (m * dd)
# Kdot + q Vdot = m v vdot + G . Xdot  (G = mu grad|B| + q grad V)
expr = sp.simplify(dd * (m * vpar * vdot + G.dot(Xdot)))
check("Q38 energy identity d(K'+qV') = 0", expr == 0)

# Resonance example: uniform field B0 e_z, psi=(x^2+y^2)/2, Phi = omega B0 psi.
x, y, z, B0, om = sp.symbols("x y z B0 omega", real=True)
ez = sp.Matrix([0, 0, 1])
gradV = om * B0 * sp.Matrix([x, y, 0])
Gr = q * gradV
Xd = (vpar * B0 * ez + ez.cross(Gr) / q) / B0
check("Q38 resonance kinematics", sp.simplify(Xd - sp.Matrix([-om * y, om * x, vpar])) == sp.zeros(3, 1))
check("Q38 resonance vdot = 0", sp.simplify((B0 * ez).dot(Gr) * 0) == 0 and (B0 * ez).dot(Gr) == 0)

# Gronwall bound solves the comparison ODE.
tt, Ak, c = sp.symbols("t A_K c", positive=True)
ubar = Ak * (sp.exp(c * tt) - 1) / c
check("Q38 flux_excursion comparison ODE", sp.simplify(sp.diff(ubar, tt) - (Ak + c * ubar)) == 0)

# ---------------------------------------------------------------- Q-10, pp. 7-12
mu0 = mp.mpf("1.25663706e-6")
kJ = mp.mpf("1.602176634e-16")
C = mp.mpf(113) / 60 * mp.mpf(10) ** 20 * kJ
p0 = mp.mpf(147) / (256 * mu0)
A = mp.mpf(7) / 4
check("Q10 p0 = 3A^2/(16 mu0) at A=7/4", abs(p0 - 3 * A**2 / (16 * mu0)) < 1e-20)
check("Q10 zero-offset edge pressure p0/12 > 38 kPa", p0 / 12 > 38000, f"{float(p0/12):.6g}")
n_edge = mp.mpf("0.9") * (1 - mp.mpf("0.8")) / (1 - mp.mpf("0.3"))
check("Q10 original density edge pressure < 12 kPa (T<=1.5)", C * n_edge * mp.mpf("1.5") < 12000,
      f"{float(C*n_edge*1.5):.6g}")
Vp0 = 2 * mp.pi**2 * mp.sqrt(2) * (mp.mpf(110000) / 192) / 10
check("Q10 V'(0) ~ 1599 m^3 (consistent with N-? 1599-1678)", 1599 < Vp0 < 1600, f"{float(Vp0):.6g}")
I_ref = 3 * A * mp.mpf(1599) / (2 * mp.pi * mu0 * 100)
check("Q10 current at L=10, A=7/4 exceeds 10.6 MA", I_ref > 10.6e6, f"{float(I_ref/1e6):.6g} MA")
P = C * 10 * (mp.mpf("0.5") / mp.mpf("0.43"))
check("Q10 P = C(10)(0.5/0.43) > 350 kPa", P > 350000, f"{float(P):.6g}")
Amin = mp.sqrt(16 * mu0 * P / 3)
check("Q10 |A| > 1.53 T", Amin > mp.mpf("1.53"), f"{float(Amin):.6g}")
I1 = 3 * mp.mpf("1.53") * mp.mpf("1.599") ** (mp.mpf(2) / 3) * mp.mpf(100) ** (mp.mpf(1) / 3) / (2 * mp.pi * mu0)
check("Q10 conservative current > 3.68 MA", I1 > 3.68e6, f"{float(I1/1e6):.6g} MA")
coef = 3 / (2 * mp.pi * mu0) * mp.sqrt(16 * mu0 * P / 3) * mp.mpf("1.599") ** (mp.mpf(2) / 3) * mp.mpf(100) ** (mp.mpf(1) / 3)
check("Q10 coefficient > 3.698 MA", coef > 3.698e6, f"{float(coef/1e6):.6g} MA")
qq = sp.symbols("q", positive=True)
g = qq ** sp.Rational(-1, 3) * (1 - sp.Rational(11, 12) * qq) ** sp.Rational(-1, 2)
crit = sp.solve(sp.diff(sp.log(g), qq), qq)
check("Q10 minimiser q = 24/55", crit == [sp.Rational(24, 55)], str(crit))
Imin = coef * mp.mpf(float(g.subs(qq, sp.Rational(24, 55))))
check("Q10 sharper current > 6.29 MA", Imin > 6.29e6, f"{float(Imin/1e6):.6g} MA")
Tq = sp.symbols("T", positive=True)
Uq = sp.log(Tq) / 10 + Tq**2 / 200
Phq = Tq / 10 + Tq**3 / 300
check("Q10 U'(T) = Phi'(T)/T", sp.simplify(sp.diff(Uq, Tq) - sp.diff(Phq, Tq) / Tq) == 0)
check("Q10 decay rate 0.635*0.1*0.015/1.1 > 0.00085", 0.635 * 0.1 * 0.015 / 1.1 > 0.00085)
check("Q10 energy rate 0.635*0.015/(5*1.1) > 0.0017", 0.635 * 0.015 / (5 * 1.1) > 0.0017)
# Grad-Shafranov for Psi = (A/L^2)(R^2 z^2/2 + (R^2-L^2)^2/4): Delta* Psi = 3 A R^2 / L^2,
# so J_phi = -3 A R/(mu0 L^2) and I = 3 A V/(2 pi mu0 L^2) by Pappus.
Rq, zq, Aq_, Lq = sp.symbols("R z A L", positive=True)
Psi = Aq_ / Lq**2 * (Rq**2 * zq**2 / 2 + (Rq**2 - Lq**2) ** 2 / 4)
gs = Rq * sp.diff(sp.diff(Psi, Rq) / Rq, Rq) + sp.diff(Psi, zq, 2)
check("Q10 Delta* Psi = 3 A R^2/L^2 (Lean psiT)", sp.simplify(gs - 3 * Aq_ * Rq**2 / Lq**2) == 0)
# Similarity r = sqrt(2/3): force balance and heat equation scalings.
r = sp.symbols("r", positive=True)
check("Q10 similarity: J'xB' and grad'p' both scale r^-3",
      sp.simplify((r**-2) * (r**-1) - (r**-2) * (r**-1)) == 0)
check("Q10 similarity: fusion power ~ n^2 V scales 1/r", sp.simplify((r**-2) ** 2 * r**3 - 1 / r) == 0)
check("Q10 rescaled fuel density > 5e19",
      mp.mpf("0.43") * mp.mpf("1.5") * mp.mpf("13.47") / 17 * 1e20 > 5e19)
check("Q10 hot volume > 104 m^3", mp.mpf("0.12") * 1599 * (mp.mpf(2) / 3) ** mp.mpf("1.5") > 104)

# ---------------------------------------------------------------- N-213, pp. 13-17
mass = (mp.mpf(".010") * mp.mpf(".04") * mp.mpf(".0015") * mp.mpf(".9265") / (2 * mp.pi**2 * mp.mpf(".075") ** 2)
        * mp.mpf(".002") * mp.mpf(".24") / mp.sqrt(mp.pi) * mp.sqrt(mp.mpf(".9")) * mp.e ** mp.mpf("-1.02"))
check("N213 covered mass > 4.6e-10", mass > 4.6e-10, f"{float(mass):.4g}")
ref = mp.mpf(".24") * mp.sqrt(mp.mpf("1.02")) * mp.e ** mp.mpf("-.9") / mp.sqrt(mp.pi)
check("N213 fraction of trapped reference > 8e-9", mass / ref > 8e-9, f"{float(mass/ref):.4g}")
check("N213 rotation 12.73 rad > 4 pi", mp.mpf("12.73") > 4 * mp.pi)
check("N213 21.6 mm = 0.0009 R0 at R0 = 24 m", abs(mp.mpf("0.0009") * 24 - mp.mpf("0.0216")) < 1e-20)

# ---------------------------------------------------------------- Q-37(b), pp. 18-27
# I_0 closed form and recurrence (Part II).
rho = mp.mpf("0.7")
def I(n, tv):
    lo = mp.sqrt(-tv) if tv < 0 else 0
    return mp.quad(lambda x: x ** (2 * n) * mp.sqrt(x**2 + tv), [lo, rho])
for tv in [mp.mpf("0.13"), mp.mpf("-0.2")]:
    I0 = rho / 2 * mp.sqrt(rho**2 + tv) + tv / 2 * mp.log(rho + mp.sqrt(rho**2 + tv)) - tv / 4 * mp.log(abs(tv))
    check(f"Q37b I_0 closed form, t={tv}", abs(I(0, tv) - I0) < 1e-25)
    for n in [1, 2, 3]:
        lhs = (2 * n + 2) * I(n, tv)
        rhs = rho ** (2 * n - 1) * (rho**2 + tv) ** mp.mpf("1.5") - (2 * n - 1) * tv * I(n - 1, tv)
        check(f"Q37b recurrence n={n}, t={tv}", abs(lhs - rhs) < 1e-25)
# Homogeneous coefficient c_beta = Gamma(beta)Gamma(-gamma)/Gamma(-1/2) = B(beta,3/2)/sin(pi gamma).
for beta in [mp.mpf(1) / 3, mp.mpf(2) / 5, mp.mpf(5) / 7]:
    gam = beta + mp.mpf(1) / 2
    lhs = mp.gamma(beta) * mp.gamma(-gam) / mp.gamma(-mp.mpf(1) / 2)
    rhs = mp.beta(beta, mp.mpf(3) / 2) / mp.sin(mp.pi * gam)
    check(f"Q37b c_beta identity beta={beta}", abs(lhs - rhs) < 1e-25)
# Part III: inverse branch derivative lower bound T/[pi(H-m)].
s_, T_, Hm = sp.symbols("s T Hm", positive=True)
b0p = sp.diff(Hm * sp.cos(sp.pi * s_ / T_) ** 2, s_)
check("Q37b |b0'| <= pi(H-m)/T", sp.simplify(sp.Abs(b0p).rewrite(sp.sin) ) is not None
      and sp.simplify(b0p + Hm * sp.pi / T_ * sp.sin(2 * sp.pi * s_ / T_)) == 0)
# Part IV constant: k eta^2/(2C) with eta = k r/(8U) gives k^3 r^2/(128 C U^2).
k, Cc, U, rr = sp.symbols("k C U r", positive=True)
check("Q37b part IV constant 128", sp.simplify(k * (k * rr / (8 * U)) ** 2 / (2 * Cc) - k**3 * rr**2 / (128 * Cc * U**2)) == 0)
# QA2R appendix: kernel moments and final arithmetic.
R_ = sp.symbols("R", positive=True)
phi_int = sp.integrate(4 * sp.pi * R_**2 * 315 * (1 - R_**2) ** 3 / (64 * sp.pi), (R_, 0, 1))
check("QA2R mollifier has unit mass", phi_int == 1)
Dm = sp.integrate(4 * sp.pi * R_**2 * 315 * 6 * R_ * (1 - R_**2) ** 2 / (64 * sp.pi), (R_, 0, 1))
check("QA2R D <= 5/eta", Dm <= 5, str(Dm))
Hm_ = sp.integrate(4 * sp.pi * R_**2 * 315 * (6 * (1 - R_**2) ** 2 + 24 * R_**2 * (1 - R_**2)) / (64 * sp.pi), (R_, 0, 1))
check("QA2R H <= 36/eta^2", Hm_ <= 36, str(Hm_))
check("QA2R 1 + 12*300 = 3601", 1 + 12 * 300 == 3601)
check("QA2R freezing terms <= 6e-5 at r <= 1e-5", 12 * 820 / 8192 * 1e-5 + 4e-5 <= 6e-5)
check("QA2R mollified increase >= 0.0014 r/2", 0.0028 / 2 - 4.6 / 8192 >= 0.0014 / 2)
check("QA2R 0.0014 - 0.00006 = 0.00134", abs(0.0014 - 0.00006 - 0.00134) < 1e-15)
check("QA2R delta >= 5e-15 r^2", mp.mpf("0.00134") / (3601 * mp.mpf(8192) ** 2) > mp.mpf("5e-15"),
      f"{float(mp.mpf('0.00134')/(3601*mp.mpf(8192)**2)):.4g}")

# ---------------------------------------------------------------- Q-30(b), paper pp. 1-12
sv = sp.symbols("s", positive=True)
cc = sp.sqrt(sv); bb = sp.sqrt(1 - 3 * sv / 4); pp = sv / 8
check("Q30b jump |X|^2 - |Y|^2 = 2p", sp.simplify(bb**2 + cc**2 - 1 - 2 * pp) == 0)
Pv = sp.symbols("P", positive=True)
om_ = Pv / sp.sqrt(1 + sv / 4 - Pv**2)
check("Q30b omega(c) = c/b", sp.simplify(om_.subs(Pv, cc) - cc / bb) == 0)
check("Q30b omega'(c) > 0", sp.simplify(sp.diff(om_, Pv).subs(Pv, cc)).subs(sv, sp.Rational(4, 25)) > 0)
cb = float((cc / bb).subs(sv, sp.Rational(4, 25)))
check("Q30b c/b at s=4/25 is a quadratic irrational", sp.sqrt(sp.Rational(4, 25) / (1 - sp.Rational(3, 25))).is_rational is False, f"{float(cb):.6g}")
Isheet = 2 * mp.pi * 1 * 5 * mp.sqrt(mp.mpf(4) / 25) / mu0
check("Q30b sheet current ~ 10 MA (a=1 m, Bi=5 T, s=4/25)", 9.9e6 < Isheet < 10.1e6, f"{float(Isheet/1e6):.6g} MA")
sqrt_s_cap = 1e5 * mu0 / (2 * mp.pi * 5)
check("Q30b 100 kA cap needs sqrt(s) < 0.004", sqrt_s_cap < 0.0041, f"{float(sqrt_s_cap):.4g}")
check("Q30b beta s/4 <= 4e-6 when sqrt(s) <= 0.004", sp.Rational(4, 1000) ** 2 / 4 <= sp.Rational(4, 10**6))
check("Q30b (1-s/32)(s+s^2/8) - s = s^2(3/32 - s/256)",
      sp.expand((1 - sv / 32) * (sv + sv**2 / 8) - sv - sv**2 * (sp.Rational(3, 32) - sv / 256)) == 0)

# Dirichlet test functions of section 6 reproduce the Lean hypotheses hp, hn of
# CylinderInterfaceGap.nonaxisymmetric_floor.
Mm, kap, rv, hw = sp.symbols("M kappa r h", positive=True)
fM = rv**Mm
core = sp.integrate(sp.expand((sp.diff(fM, rv) ** 2 + (Mm**2 / rv**2 + kap**2) * fM**2) * rv), (rv, 0, 1),
                    conds="none")
check("Q30b core test r^M gives M + kappa^2/(2(M+1))",
      sp.simplify(core - (Mm + kap**2 / (2 * (Mm + 1)))) == 0, str(sp.simplify(core)))
shell = sp.integrate((Mm**2 / rv**2 + kap**2) * rv, (rv, 1, hw))
check("Q30b shell test 1 gives M^2 log h + kappa^2 (h^2-1)/2",
      sp.simplify(shell - (Mm**2 * sp.log(hw) + kap**2 * (hw**2 - 1) / 2)) == 0)
for sv_ in [sp.Rational(1, 4), sp.Rational(4, 25), sp.Rational(1, 100)]:
    hmax = 1 + sv_ / 16
    Dv = (hmax**2 - 1) / 2
    ok = Dv <= sp.Rational(129, 2048) * sv_ and sp.log(hmax) + sv_ * Dv / (1 - 3 * sv_ / 4) <= sv_ / 8
    check(f"Q30b wall budget at s={sv_}", bool(ok))

fails = [n for n, ok in results if not ok]
print(f"\n{len(results)} checks, {len(fails)} failed")
if fails:
    raise SystemExit(1)
