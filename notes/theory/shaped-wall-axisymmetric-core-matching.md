# An axisymmetric pressure core inside the original shaped vessel

| Field | Value |
|---|---|
| ID | N-294 |
| Kind | Exact smooth pressure construction and vacuum matching obstruction |
| Addresses | G-1, G-2, G-4, G-8, Q-30, Q-39 |
| Depends on | N-220 for the Euclidean wall, N-254 for the earlier marked-field test, N-265 for the bore volume, N-285 and N-293 for the optional operating-point comparison |
| Status | The geometry, localized equilibrium and sharp plateau construction are manuscript results. Lean verifies the rotation-defect continuation for an analytic defect, the Hodge and cut tests, the numerical cut-sign margin, the vector localization identity, the logarithmic slope bound and the compact-field pressure virial. |
| Last updated | 10 December 2026 |

The actual N-220 wall can enclose an exact smooth current-carrying equilibrium with **any two pressures \(p_h>p_e>0\)** on a hot toroidal core and a cooler outer plateau. Its magnetic field is supported on the shell between the plateaus. The construction has a sharp price in hot volume and has zero magnetic field at the wall. For the given wall Fourier packet, that zero exterior field is forced on **every** smooth axisymmetric core about the device axis matched directly to a current-free exterior, at least for \(0<\epsilon\le10^{-30}\). The exterior's toroidal plasma current and magnetic drive periods may be chosen freely. A separate virial excludes compact magnetic support for the macroscopic N-285 thermal operating point. [Original geometry](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Lean checks](../../PlasmaLean/Design/AxisymmetricCoreMatching.lean)

## How symmetry reaches the vacuum

Use the laboratory rotation generator \(X=(-y,x,0)=R e_\phi\). Suppose \(\Omega\) is the connected vessel, \(B\) is a smooth solenoidal physical field tangent to its wall, \(J=\operatorname{curl}B/\mu_0\), and all current is confined to a compact axisymmetric core. Assume the physical field is axisymmetric on a nonempty open part of the core and the current is infinitesimally axisymmetric throughout \(\Omega\). A smooth axisymmetric Grad–Shafranov core matched to vacuum without a current sheet satisfies these hypotheses. An axisymmetric scalar pressure or current alone does not prescribe the symmetry of an added harmonic drive.

The rotation defect \(W=[X,B]=(X\cdot\nabla)B-(B\cdot\nabla)X\) satisfies
\[
 \operatorname{div}W=0,\qquad \operatorname{curl}W=\mu_0[X,J]=0.
\]
Indeed proper Euclidean rotations commute with divergence and curl; differentiate locally at time zero. This argument is local on the original domain even when a finite rotation does not preserve its wall. Thus \(\Delta W=0\) componentwise, also distributionally for a regular matched field. Interior harmonic analyticity and the identity theorem propagate \(W=0\) from the core to the entire connected domain. No analyticity of the current profiles is required. Vacuum analyticity alone would give no such conclusion if a nonaxisymmetric current sheet or distributed transition current forced the defect.

In the connected exterior gap \(D\), Cartan's identity for the closed form \(B^\flat\) now gives \(d(B\cdot X)=0\), so \(B_\phi=C/R\) for a single constant \(C\). The gap avoids the laboratory rotation axis. The two meridional components also have zero \(\phi\)-derivative wherever defined. These are local statements in cylindrical coordinates. A circle of fixed \((R,Z)\) may meet the actual wall.

There is a shorter exclusion if the annular gap is bounded by an inner magnetic torus of revolution and the wall, and the meridional period is zero. A circular longitude in the inner collar has circulation \(2\pi C\). The other generator has zero period for both \(B^\flat\) and \(d\phi\), so \(B=C\nabla\phi+\nabla u\) for a single-valued \(u\). Here \(\nabla u\cdot\nabla\phi=0\). Integration by parts with zero normal field on both boundaries yields \(\int_D|\nabla u|^2=\int_D B\cdot\nabla u=0\). A nonzero \(C\nabla\phi\) would make the entire wall invariant under rotation. The N-220 wall has only a finite group of rigid symmetries. The same argument works for another axis when it misses the gap and its angle gives the stated longitudinal marking. [Wall symmetry proof](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-symmetries.md)

## Two independent geometric tests remove both exterior field components

The following argument uses the actual N-220 harmonics and permits nonzero meridional period. Scale lengths by the reference minor radius; \(R=N+r\cos\theta,\ Z=r\sin\theta,\ s=N\phi\), and write \(w=1+\epsilon h+\epsilon^2 k\) for the outer radius. Here \(N=\lceil2^{-37}\epsilon^{-2}\rceil\). Take an axisymmetric compact inner region containing the currents with positive wall clearance and connected outer gap. The inner boundary need not be a magnetic surface. The statement also applies to a smaller axisymmetric compact current support inside such a region.

**Azimuthal component.** The total flux through a cut of constant \(\phi\) is independent of the cut, by divergence and wall tangency. Its core contribution is independent of \(\phi\), as is the integral of \(R^{-1}\) over the core cut. If \(C\ne0\), constancy in the gap therefore requires that
\[
 A(s)=\frac1{2\pi}\int_0^{2\pi}\int_0^{w(\theta,s)}
                    \frac{r}{1+r\cos\theta/N}\,dr\,d\theta
\]
be constant. The measure here is ordinary meridional area weighted by \(N/R\), from \(B_\phi=C/R\); a physical volume Jacobian would give the wrong test.

Subtract the same expression at \(w=1\). At zero bend the integrand after radial integration is \(\epsilon h+\epsilon^2(k+h^2/2)+\epsilon^3hk+\epsilon^4 k^2/2\). The angular mean of \(h\) vanishes. Each \(h\) mode has angular index 1 or 2 and positive longitudinal frequency between 1 and 26. In the angular mean of \(h^2\) only equal angular indices can pair, giving **differences** of axial frequencies, all below 26. Consequently the real cosine coefficient of \(A\) at 26 is \(\epsilon^2 k_{0,26}+E\), with
\[
 -8341882867<k_{0,26}<-8341882866,\qquad |E|\le 2.4\,10^{29}\epsilon^3
 \quad(0<\epsilon\le10^{-30}).
\]
For the error estimate use \(H=\sum|h_{jn}|<7\,10^8,\ K=\sum|k_{jn}|<1.6\,10^{20}\), \(\kappa=1/N\le2^{37}\epsilon^2\), and \(w<2\). Over the integration segment between 1 and \(w\), replacing \(r/(1+\kappa r\cos\theta)\) by \(r\) costs at most \(8\kappa |w-1|\). The cubic and quartic polynomial remainders are bounded by \(\epsilon^3(HK+\epsilon K^2/2)\). A real cosine coefficient of a bounded function is at most twice its supremum. These estimates give the displayed error, including the bend. The coefficient is strictly negative, hence \(C=0\).

**Meridional component.** At \(s=0,\pi\) the leading difference of the two projected radial curves is
\[
 h(\theta,0)-h(\theta,\pi)=2S\cos\theta,\qquad
 S=\sum_{j=1}h_{jn}\in(-394856,-394855).
\]
Here and below \(\sum_{j=1}\) means summing frequencies at angular index \(j=1\). At \(\theta=\pi/2\),
\[
 h_s(\pi/2,\pi)=-D,\qquad D=\sum_{j=1}n h_{jn}\in(-13481110,-13481109).
\]
The indices 1 and 2 in \(h\) have respectively odd and even longitudinal frequencies. The two cuts cross transversely at \(\theta_*\) within \(10^{-5}\) of \(\pi/2\). Indeed the leading difference changes sign at the two endpoints with magnitude \(>7\), whereas the scaled perturbation \(\epsilon|k(\theta,0)-k(\theta,\pi)|< 3.2\,10^{-10}\). Its leading angular derivative has magnitude \(>7\,10^5\) on that interval; the angular error is at most \(8\epsilon K\). Also \(h_s(\theta,\pi)\) differs from its central value by at most \(52H\,10^{-5}\), and \(\epsilon|k_s|\le52\epsilon K\). Thus \(w_s(\theta_*,\pi)\ne0\). The implicit function theorem now gives crossings of the fixed cut \(0\) with nearby cuts \(s\), with nonzero \(d\theta_*/ds\); they sweep an open arc on the fixed cut.

To identify field values on two cuts, let \(w_-(\theta)=\min_s w(\theta,s)\). A radial band just inside this common envelope is clear of the compact axisymmetric core by its positive clearance. All azimuths are present there and the meridional components agree there by \([X,B]=0\). At each fixed \(\theta\) these components are real analytic in \(r\) through the vacuum up to each respective wall. Equality on the common band extends to the interior common radial segment, and by continuity to the crossing. At a crossing the meridional field is tangent to two transverse curves, hence is zero. On the fixed section it vanishes along the whole arc. To see why this forces a vacuum field to vanish, rotate the local meridional solution to a small artificial three-dimensional wedge. Extend by zero across the revolved arc. Both its normal and tangential traces are zero, so its divergence and curl vanish distributionally across it. Componentwise harmonic unique continuation gives zero on the interior side, hence on the connected physical vacuum gap. No analytic extension through the physical wall is assumed.

These tests exclude a nonzero vacuum guide even with arbitrary external drive sources that leave the gap source-free and the wall tangent. They were proved at an explicit sufficiently weak amplitude. For larger admissible amplitudes the cut coefficient and crossing test can be rechecked. If the supported current also repeats each device cell, the machine axis is the only possible continuous rotation axis of a nonzero current: extend the current by zero, and use the centroid of \(|J|^2\) to put both axes through a common point. Conjugating a different continuous rotation axis by the cell rotation yields two distinct lines for \(N\ge3\). Their infinitesimal generators and their bracket span \(\mathfrak{so}(3)\). A rotation-equivariant vector field about this point is radial; radial flux conservation and regularity force a compact divergence-free current to vanish. Without cell repetition, the two Fourier tests concern the laboratory axis.

The original interval checker produces all three signed inputs. The following snippet runs from its directory and prints lower and upper integer endpoints. [Packet conventions and cut geometry](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Existing coefficient checker](../reasoning/2026-12-09-shaped-wall/computations/wall_fourier.py)

~~~python
import wall_fourier as w
h, k = w.wall_coefficients()
odd = [(n, x) for (j, n), x in h.items() if j == 1]
zero = w.fp.Interval(0, 0)
for x in (k[0, 26], sum((x for _, x in odd), zero),
          sum((x.times_nonnegative_integer(n) for n, x in odd), zero)):
    print(x.lo // w.fp.SCALE, -((-x.hi) // w.fp.SCALE))
~~~

## A smooth positive equilibrium at any prescribed pressure contrast

Gavrilov constructs an axisymmetric steady Euler seed in an arbitrarily small tubular neighborhood of a circle. In a punctured tube its pressure coordinate \(x>0\) has regular toroidal levels, decreases to zero at the circle, and its field \(u\) satisfies
\[
 \nabla\cdot u=0,\quad (u\cdot\nabla)u=-\nabla x,\quad u\cdot\nabla x=0,\quad |u|^2=3x .
\]
One can absorb a fixed reference mass density into \(x\) and \(u\), giving them units Pa and \(\sqrt{\rm Pa}\). Place the circle on the machine centreline, and choose \(b>0\) small enough that \(\{x\le b\}\) fits strictly inside the actual wall. Given \(0<a<b\), take \(\omega(x)\) smooth with support in \((a,b)\). Define
\[
 B=\sqrt{\mu_0}\,\omega(x)u,\quad
 Y(x)=p_e+\int_x^b\omega(v)^2\,dv,\qquad
 p=Y(x)-\tfrac32 x\omega(x)^2.
\]
Continue by \(B=0,\ p=p_e\) outside, and \(B=0,\ p=Y(a)\) in the inner core. The cutoff makes these extensions smooth. Indeed \((B\cdot\nabla)B/\mu_0=-\omega^2\nabla x=\nabla Y\) and \(|B|^2/(2\mu_0)=3x\omega^2/2\); the physical scalar force balance follows. A nonzero compactly supported field of this type carries current, since a globally curl-free and solenoidal smooth compact field is zero. Its net toroidal current through a whole vessel cut is zero by Ampère's law on the field-free wall. [Gavrilov, main theorem, §§3–4 and Remark 5](https://arxiv.org/pdf/1810.08020) · [Constantin, La and Vicol, Theorem 2 and localization following (108)](https://arxiv.org/pdf/1903.11699)

Set \(t=\log(b/x)\), \(T=\log(b/a)\), \(G(t)=\log(Y(x)/p_e)\). Then \(k(t)=G'(t)=x\omega^2/Y\) and \(p=Y(1-3k/2)\). For every nonnegative-pressure localization this gives the sharp bound
\[
 \log(p_h/p_e)\le \tfrac23\log(b/a),\qquad
 \frac{|\{x\le a\}|}{|\{x\le b\}|}=\frac ab\le (p_e/p_h)^{3/2}.
\]
The volume identity uses Euclidean physical volume. To verify it, write \(V(x)=|\{x'\le x\}|\). The coarea formula makes \(V\) differentiable at the regular levels here. Full-space stress balance for the compact perturbation of \(p_e\) gives \(\int[3(Y-p_e)-3x\omega^2]dV=0\). Fubini therefore gives \(\int_0^b [V(s)-sV'(s)]\omega(s)^2ds=0\) for every smooth cutoff supported away from zero. Thus \(V(s)=c s\), consistent with Gavrilov's final volume calculation. This argument uses no regularity of the uncut azimuthal velocity at the circle.

Conversely, let \(p_h>p_e>0\) and choose any \(a/b<(p_e/p_h)^{3/2}\). A compactly supported smooth \(0\le\chi\le1\) on \((0,T)\), equal to one except near the ends, can have \(\int_0^T\chi^2>(3/2)\log(p_h/p_e)\). Put
\[
 A=\frac{\log(p_h/p_e)}{\int_0^T\chi^2},\quad
 Y=p_e\exp\!\left(A\int_0^t\chi^2\right),\quad
 \omega(x)=\sqrt{A Y/x}\,\chi(t).
\]
Then \(0\le k=A\chi^2<2/3\), \(p>0\) everywhere, and the plateau pressures are exactly \(p_h,p_e\). For a genuinely smooth nontrivial cutoff equality in the volume inequality is impossible, since \(k=0\) on end neighborhoods. By taking a slightly wider interval the bound can be approached. This yields an exact equilibrium inside the nonaxisymmetric Euclidean vessel. It sacrifices the guide on both plateaus and supplies no thermal confinement, kinetic wall realization, stability or independent coil design.

## Macroscopic hot volume and the material edge

Any weak static scalar-pressure equilibrium with zero field on the wall and **constant actual inner wall pressure** \(p_e\) obeys
\[
 3|\Omega|\,p_e=3\int_\Omega p\,dV+\int_\Omega |B|^2/(2\mu_0)\,dV .
\]
Use full Euclidean dilation in the divergence-free total stress; the boundary traction is \(p_e n\) and \(\int_{\partial\Omega}x\cdot n\,dS=3|\Omega|\). In particular, a true zero-pressure vacuum exterior excludes all nontrivial nonnegative pressure and magnetic field compactly supported inside. A positive exterior gas pressure can supply the missing boundary stress as it does above.

For the N-265/N-285 geometry, the hot round tube of radius \(0.60\ell\) lies inside a vessel contained by the round tube of radius \(1.00034\ell\). Both full tubes have physical volume \(2\pi^2R r^2\) at minor radius \(r\), since the linear bend Jacobian integrates to zero in the poloidal angle. Thus the true Euclidean hot-volume fraction exceeds \(0.359\). If the hot region has \(p\ge429000\) Pa and \(p\ge0\) elsewhere, the virial requires \(p_e\ge154011\) Pa. The N-293 locally neutral semiclassical, specular charged trace with equal normal and scalar pressure and whole-wall gross incidence at most 600 W/m² requires \(p_e<18.5\) Pa; even 10 MW/m² requires \(p_e<61000\) Pa. Neither operating point admits this compact-field route at **any** choice of uniform positive edge pressure. These estimates concern gross wall incidence in that trace model. A material that supplies independent stress, a different wall kinetic law, or an exterior magnetic traction needs a new budget. [N-285 hot-core specification](shaped-wall-protected-pulse-performance.md) · [N-293 pressure and wall conversion](shaped-wall-wall-pressure-field-budget.md)

There is an instructive failed guide-field modification. In an axisymmetric Grad–Shafranov equation the swirl profile \(F=RB_\phi\) enters as \(F F'=(F^2)'/2\). Adding a positive constant to \(F^2\) and choosing a smooth root preserves that source at fixed \(p(\psi)\); in the originally field-free exterior it gives \(C e_\phi/R\). The weighted-cut test rules out precisely this proposed guide on the actual wall.

An actual nonaxisymmetric current-carrying transition is still a possible equilibrium design: its symmetry defect has a source. An independently supported internal winding or a current sheet changes the matching problem. A helical diffeomorphism of the present core would also pull back the Euclidean metric in the force law, so it needs its own Euclidean force-balance proof. N-254 tests equality with a particular marked trace; the two cut tests here require no such equality. [Earlier marked axisymmetric obstruction](shaped-wall-axisymmetric-and-braided-seeds.md)
