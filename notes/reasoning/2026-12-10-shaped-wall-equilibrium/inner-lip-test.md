# The inner edge of a wall-distance pressure layer

The smooth current-neutral N-220 collar that passes all affine force and torque tests fails the local static MHD equation. At the inner edge of its transition it recovers the prescribed harmonic guide \(H\) exactly. Its pressure profile requires that edge to be a magnetic surface, but \(H\) crosses it. For the small affine-balanced branch and fixed layer width, the supremum of the residual force is bounded **above and below** by positive constants times the wall amplitude \(\epsilon\). [Field, pressure and vacuum-collar construction](divergence-free-collar.md)

## Normal component on an inner parallel surface

Use the original dimensionless cell units. Write \(\theta,s\) for meridional angle and longitudinal cell coordinate. The wall is \(r=a+\epsilon w(\theta,s)+O(\epsilon^2)\), with \(\partial_s w=\partial_r f(a,\theta,s)\), and the filled guide has potential \(s+\epsilon f+O(\epsilon^2)\). Its strength tends to one in these units. The bend \(\kappa=O_L(\epsilon^2)\) does not enter the first variation. Let \(u\) be the physical inward normal distance expressed in the same length units. Fix a collar \(0\le d\le d_0<a\) on which the normal map is injective.

The surface \(u=d\) has radial graph \(r=a-d+\epsilon w(\theta,s)+O(\epsilon^2)\) in Eulerian cell angles. Indeed, in the straight coordinates its location at a wall footpoint is

\[
 (a-d+\epsilon w)e_r+
   \epsilon d\,w_\theta e_\theta/a+(s+\epsilon d\,w_s)e_s+O(\epsilon^2).
\]

The last two displacements only reparametrize the surface at first order. The outward normal of the radial graph has longitudinal component \(-\epsilon w_s+O(\epsilon^2)\), whereas the guide has radial component \(\epsilon f_r(a-d,\theta,s)+O(\epsilon^2)\). The inward-distance gradient has the opposite sign to the outward normal. Thus

\[
 (H\cdot\nabla u)|_{u=d}
 =\epsilon\,[f_r(a,\theta,s)-f_r(a-d,\theta,s)]+O(\epsilon^2d).
 \tag{1}
\]

The weaker \(O(\epsilon^2)\) error suffices for each fixed \(d>0\). For the displayed uniform version, use the smooth up-to-wall fixed-cell Neumann expansion and differentiate the normal graph once in \(d\) on a smaller common closed collar. The first-order remainder and its \(d\)-derivative are \(O(\epsilon^2)\). The undifferentiated remainder vanishes at \(d=0\) because \(H\) is exactly wall-tangent. Integrating its derivative proves the extra factor \(d\). [N-220 guide, wall primitive and fixed-cell estimates, §§1–2](../2026-12-09-shaped-wall/05_final_manuscript.md)

Select any nonzero first-packet mode \(A I_j(nr)\sin(j\theta-ns)\), where \(j=1\) or \(2\), \(n>0\). Its longitudinal frequency is distinct from the others. The coefficient in the bracket in (1) is \(An[I_j'(na)-I_j'(n(a-d))]\). The defining power series has positive coefficients and includes a term of degree at least two, so \(I_j''(x)>0\) for \(x>0\). Its minimum is positive on \([n(a-d_0),na]\). Taking the sine Fourier coefficient in (1), and bounding that linear functional by the supremum norm, gives a packet-dependent \(c_0>0\) such that

\[
 \|(H\cdot\nabla u)|_{u=d}\|_\infty\ \ge c_0\epsilon d
 \qquad(0<d\le d_0)
\]

for all sufficiently small positive \(\epsilon\). In particular **no positive inner distance surface in this collar is everywhere tangent to the guide**. This concerns parallel surfaces to the specified material wall. The N-220 interior invariant tori have their own shapes. [Modified Bessel power series, NIST DLMF 10.25.2](https://dlmf.nist.gov/10.25.E2)

## Exact exclusion at the cutoff

Let \(d_*=\sup\{u:\chi(u)>0\}\) be the actual last point of the smooth cutoff, rather than the nominal collar width where the cutoff is already zero. Choose the fixed collar so \(0<d_*\le d_0\). At \(u=d_*\) both lifts vanish, including their first cutoff factors, so \(B=H\) for any finite choice of their amplitudes. The pressure bump has compact support away from this inner edge. Thus \(p=p_0(u)\) there. For the reference field and pressure write

\[
 b=\chi+k(u)\chi',\qquad k(u)=(au-u^2/2)/(a-u)>0,\qquad
 p_0=\big[(B_*+\Delta)^2-(B_*+\Delta b)^2\big]/(2\mu_0).
\]

There are levels \(d_i\uparrow d_*\) with \(p_0'(d_i)\ne0\). Otherwise \(p_0\) equals its core constant on a full left neighborhood. Positivity of \(B_*+\Delta b\) and \(\Delta>0\) would imply \(b=0\) there, so that \(\chi'=-\chi/k(u)\) with \(\chi(d_*)=0\). Uniqueness for this regular scalar equation contradicts the definition of \(d_*\).

For any exact static equilibrium \(J\times B=\nabla p\) implies \(B\cdot\nabla p=0\). On every surface \(u=d_i\) this forces \(B\cdot\nabla u=0\) at every point. Continuity along the normals forces \(H\cdot\nabla u=0\) everywhere on \(u=d_*\), contradicting (1). This excludes the exact field and pressure family for each sufficiently small positive amplitude. The argument also applies to any smooth matching field which recovers \(H\) on that parallel surface and has a distance-only pressure with nonzero slopes accumulating there.

## Force scale on the tuned branch

For the two relative-flux lifts with the same cutoff, restriction to a distance surface kills \(d\chi\wedge\alpha\) identically. In physical units the exact normal component is therefore

\[
 B\cdot\nabla u=(1+c\chi)\,H\cdot\nabla u+
                      t\chi\,\nabla\Phi\cdot\nabla u ,
\]

where \(c=\Delta/B_*>0\), \(|t|\le C_t\epsilon\) in tesla on the selected small root, and \(\nabla\Phi\) is uniformly bounded on the fixed collar. Restore physical scales in (1), or use compactness of \(d\in[d_*/2,d_*]\), to obtain \(\|H\cdot\nabla u\|_\infty\ge c_1\epsilon\) tesla throughout this range. Choose a **single** \(d_i\) close enough to the lip that \(C_t\|\nabla\Phi\|_\infty\chi(d_i)<c_1/2\), \(p'_0(d_i)\ne0\), and the pressure bump is absent. This choice precedes taking \(\epsilon\to0\). It gives \(\|B\cdot\nabla u\|_\infty\ge c_1\epsilon/2\) on that level. If \(|B|\le B_{\max}\), then \(F=J\times B-\nabla p\) satisfies

\[
 \|F\|_\infty\ge
 \frac{|p_0'(d_i)|\,c_1}{2B_{\max}}\,\epsilon .
\]

Together with the fixed-width upper bound this proves the stated order of the error in \(\mathrm{N\,m^{-3}}\). The lower coefficient can be small for a very flat cutoff and is unevaluated. The conclusion leaves open a transition ending on an actual invariant torus, a pressure with differently shaped level surfaces, and other magnetic designs on this wall.
