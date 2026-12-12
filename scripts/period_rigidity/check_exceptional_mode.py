"""Falsification test of the exceptional case (n, k) = (5, 3) of Section 15 of the period-rigidity
note: leading term Phi0 = P_4(cos t)/r^5 (l = 4, n = 5); first correction of degree 5 with
azimuthal frequency m. The note says the general linearized identity vanishes only at (5, 3) and
that an exact check there is nonzero; translations are m = 1. Reuses the jet code."""
import importlib.util, sys
spec = importlib.util.spec_from_file_location("ms", sys.argv[1]); ms = importlib.util.module_from_spec(spec)
src = open(sys.argv[1]).read().split('print("(i) leading multipoles')[0]
exec(compile(src, "ms", "exec"), ms.__dict__)
import sympy as sp
pts = [(sp.Rational(3, 7), sp.Rational(-2, 5), sp.Rational(5, 4)), (sp.Rational(4, 5), sp.Rational(1, 7), sp.Rational(3, 5))]
Phi0 = ms.multipole(4, 0, 'cos')
for m in range(1, 6):
    out = []
    for p in pts:
        J0, J1 = ms.jet(Phi0, p), ms.jet(ms.multipole(5, m, 'cos'), p)
        eps = sp.Float('1e-15', 40)
        out.append(float((ms.Rval(J0 + eps*J1) - ms.Rval(J0 - eps*J1)) / (2*eps)))
    print(f"l=4 k=5 m={m}: dR/de =", [f"{v: .3e}" for v in out], "<- translation" if m == 1 else ("<- exceptional (n,k)=(5,3)" if m == 3 else ""))
