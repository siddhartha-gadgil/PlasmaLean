"""Sanity checks of the rank identity R(B) = dq ^ dp ^ dw (period-rigidity note, Sec. 1, 11-12, 16).
q = B.B, p = B.grad q, w = B.grad p, R = det(grad q, grad p, grad w). Untrusted; sympy."""
import sympy as sp
x, y, z = sp.symbols('x y z', real=True)
X = sp.Matrix([x, y, z])
def R_of(Phi, pt):
    B = sp.Matrix([sp.diff(Phi, v) for v in (x, y, z)])
    grad = lambda f: sp.Matrix([sp.diff(f, v) for v in (x, y, z)])
    q = (B.T*B)[0]; p = (B.T*grad(q))[0]; w = (B.T*grad(p))[0]
    M = sp.Matrix.hstack(grad(q), grad(p), grad(w)).T
    return sp.nsimplify(M.subs(dict(zip((x, y, z), pt))).det()), (q, p, B)
r = sp.sqrt(x**2 + y**2 + z**2)
cases = {
  "linear, A=diag(1,2,-3)":      (x**2 + 2*y**2 - 3*z**2)/2,
  "linear, A=diag(1,1,-2) (axisymmetric)": (x**2 + y**2 - 2*z**2)/2,
  "dipole z/r^3 (axisymmetric)":  z/r**3,
  "quadrupole P2: (2z^2-x^2-y^2)/r^5": (2*z**2 - x**2 - y**2)/r**5,
  "quadrupole (x^2-y^2)/r^5 (not axisymmetric)": (x**2 - y**2)/r**5,
  "quadrupole xz/r^5 (axis tilted)": x*z/r**5,
  "xyz (Q-25 instance)":           x*y*z,
}
for name, Phi in cases.items():
    for pt in [(1, 1, 1), (sp.Rational(1, 2), sp.Rational(1, 3), 2)]:
        val, _ = R_of(Phi, pt)
        print(f"{name:48s} at {pt}: R = {sp.N(val, 6)}")
# dq ^ dp nonzero for the dipole (Sec. 16 uses it)
_, (q, p, B) = R_of(z/r**3, (1, 1, 1))
gq = sp.Matrix([sp.diff(q, v) for v in (x, y, z)]); gp = sp.Matrix([sp.diff(p, v) for v in (x, y, z)])
print("dipole |dq ^ dp| at (1,0,1):", sp.N(gq.cross(gp).subs({x: 1, y: 0, z: 1}).norm(), 6))
