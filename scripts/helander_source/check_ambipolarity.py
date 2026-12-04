"""Re-derive the ambipolarity algebra, the electron-root threshold (2.5) and M^(1/7)
of Helander et al., arXiv:2405.07085v2 (Section 2). Untrusted check; sympy."""
import sympy as sp
L, u, x, tau, di, de, ei, ee = sp.symbols('L u x tau delta_i delta_e eta_i eta_e', real=True)
# D_e (L + u + de*ee*L) = D_i (L - tau*u + di*ei*L), u = e E_r / T_e, x = D_e/D_i
sol = sp.solve(sp.Eq(x*(L + u + de*ee*L), L - tau*u + di*ei*L), u)[0]
claim = (1 + ei*di - (1 + ee*de)*x)/(x + tau)*L
print("E_r formula matches:", sp.simplify(sol - claim) == 0)
# positivity for L<0, x+tau>0: u>0 iff (1+ei di) - (1+ee de) x < 0;
# equals x > (1+ei di)/(1+ee de) only when 1+ee de > 0 (hidden hypothesis)
# threshold (2.5): x = D_e/D_i with the stated scalings, solve x = 1 for tau
eps, rho, v, nu_i, M, c, a = sp.symbols('epsilon rho_star v_T nu_i M c a', positive=True)
tau_p = sp.symbols('tau', positive=True)
v_de = tau_p*rho*v
nu_e = sp.sqrt(M)*nu_i/tau_p**sp.Rational(3, 2)
D_e = eps**sp.Rational(3, 2)*v_de**2/nu_e
omega_E = rho*v/a
D_i = c*sp.sqrt(nu_i)*rho**2*v**2/omega_E**sp.Rational(3, 2)
xr = sp.simplify(D_e/D_i)
tstar = sp.solve(sp.Eq(xr, 1), tau_p)
nu_star = sp.symbols('nu_star', positive=True)
expected = M**sp.Rational(1, 7)*c**sp.Rational(2, 7)*(nu_star/(eps*rho))**sp.Rational(3, 7)
got = [sp.simplify(t.subs(nu_i, nu_star*v/a)) for t in tstar]
print("tau_* matches (2.5):", any(sp.simplify(g/expected - 1) == 0 for g in got), got)
for name, Mval in [("hydrogen", 1836.15), ("D-T average (2.5 m_p)", 2.5*1836.15)]:
    print(f"M^(1/7), {name}: {Mval**(1/7):.3f}")
