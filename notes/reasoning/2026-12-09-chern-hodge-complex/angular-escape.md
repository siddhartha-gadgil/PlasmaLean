# An exact particle-escape theorem for angular holomorphic vacuum fields

Consider a noncritical angular chart of a bounded Euclidean device away from the origin. Let \(r=|X|\), \(w=(x+iy)/(r+z)\), and let \(R(w)\) be holomorphic there, without zeros or poles. The real part \(\Psi=\log|R(w)|\) is single-valued. The imaginary part \(\Phi=\arg R(w)\) may have a longitudinal period. The spherical metric is conformal in \(w\), so \(\Phi\) is harmonic on the sphere and its radius-independent extension is harmonic in three dimensions. Put \(B=\nabla\Phi,\ S=|B|,\ b=B/S\). The spherical Cauchy–Riemann equations, with the orientation at the north pole fixed by \(x,y\), give
\[
 \nabla\Psi=B\times e_r,\qquad b\cdot e_r=0,\qquad \partial_r S=-S/r .
\]
The [Cassini construction](twistor.md) with \(R(w)=w^2-1\) has a smooth magnetic wall and a real along-line mirror well on each closed line. These same identities yield two independent confinement obstructions.

## Static collisionless guiding centres

Take \(m>0,q\ne0,\mu\ge0\), no electric field, and the first-order Littlejohn equations. In a vacuum region they give
\[
 \dot X=vb+\left[\frac{\mu}{q S}+\frac{m v^2}{q S^2}\right]b\times\nabla S,
 \qquad H=mv^2/2+\mu S .
\]
Project onto \(\nabla\Psi\). Only the radial derivative of \(S\) contributes. The result is the signed **instantaneous** identity
\[
 \frac{d\Psi}{dt}=-\frac{\mu S+mv^2}{qr}
                 =-\frac{H+mv^2/2}{qr}.
\]
Thus every positive-energy guiding centre exits a compact regular tube with \(r\le r_+\) and \(\Psi_-\le\Psi\le\Psi_+\) within time at most \(|q|r_+(\Psi_+-\Psi_-)/H\). Replacing the width by the remaining one-sided range from the birth improves the estimate. At zero parallel velocity the magnetic-gradient drift keeps the same sign for \(\mu>0\). Two turning points on the frozen field line therefore coexist with actual monotone escape. A common field-strength multiplier can be absorbed into both \(\Phi\) and \(\Psi\) when using physical units. [Vacuum and guiding-centre conventions](../2026-12-09-conceptual-stellarator-design/mirror-recurrence.md) · [Guiding-centre magnetic trapping](https://arxiv.org/abs/2211.13367)

## Full collisionless Lorentz trajectories

For \(m\dot V=qV\times B\), write \(v_r=V\cdot e_r\), \(V_T=V-v_r e_r\). Since \(\dot e_r=V_T/r\), the same Cauchy–Riemann identity gives
\[
 \frac{d}{dt}(m v_r-q\Psi)=\frac{m|V_T|^2}{r}.
\]
Suppose a forward positive-speed orbit stayed in a compact subset of the regular spatial chart. Energy conservation makes its phase orbit precompact. The displayed increasing observable is bounded there, so it is constant on its nonempty invariant limit set. This forces \(V_T=0\) along every entire orbit in that set. Along such an orbit the unit radial direction is constant and the nonzero, constant speed must be purely radial with fixed sign. Its radius cannot remain in a compact interval. This contradiction proves escape. The argument works backwards as well. On any fixed compact set and positive compact speed band, a finite common upper bound on uninterrupted residence follows by compactness and continuous dependence. The proof here gives the displayed numerical formula only for guiding centres.

## A check using the frozen action

For the Cassini example write \(s=|R|\in(0,1)\), \(t=\arg R\). Its strength is \(S=F_s(t)/r\) where \(F_s(t)>0\) is independent of radius. Arclength along a line is \(dt/S\). At fixed absolute mirror height \(h\), the one-way normalized action between simple roots is
\[
 J_h(r,s)=\int_{t_-}^{t_+}\frac{r}{F_s(t)}
              \sqrt{h-F_s(t)/r}\,dt .
\]
Both endpoint terms vanish on differentiation, and the derivative integrand for \(\partial_r J_h\) is \(\sqrt{h-F_s/r}/F_s+1/(2r\sqrt{h-F_s/r})>0\). Regular action contours consequently cannot close in a disk of \((r,s)\) labels: at an extremum of \(s\) on such a contour its tangent would be radial. This frozen-action test agrees with the stronger direct equations.

The proof identifies which assumptions a construction may change. A variation that breaks radial homogeneity can change the sign of \(\partial_rS\), and a superposition of angular or spatial data need not admit the same globally bounded conjugate \(\Psi\). A controlled way to reject small perturbations on a *specified* compact band is to retain the original \(\Psi\) and check that \(d\Psi(\dot X)\) stays uniformly one-signed. At positive energies bounded below the displayed identity supplies a strict margin, stable under sufficiently small \(C^1\) vacuum-field perturbations on a regular band. No general statement about spatial holomorphic potentials follows without those hypotheses.

## Effect of an electrostatic potential

With the time-independent potential \(\varphi_E\) and electric field \(-\nabla\varphi_E\), the first-order spatial velocity acquires \(b\times\nabla\varphi_E/S\). The full Lorentz acceleration acquires \(-q\nabla\varphi_E/m\). The two identities become
\[
 \dot\Psi=\partial_r\varphi_E-\frac{\mu S+mv^2}{qr},\qquad
 \frac{d}{dt}(m v_r-q\Psi)=\frac{m|V_T|^2}{r}-q\partial_r\varphi_E .
\]
Here \(r\) denotes geometric distance from the centre of the harmonic morphism. An electric potential depending only on \(\Psi\) has zero geometric radial derivative. It leaves the guiding-centre sign obstruction in place, with a strict uniform margin on any compact band \(\mu\ge\mu_0>0,\ S\ge S_0>0\). A geometric radial gradient can compensate the magnetic term for a selected phase state. At the same position it cannot cancel that term for both signs of charge when both magnetic numerators are positive. In particular a fixed-sign gradient reinforces the escape of one sign of charge throughout the regular band. This is a statement about a *specified angular geometry*. Computing an ambipolar potential on actual stellarator flux surfaces involves additional transport physics. [Helander et al., §§2–3](https://arxiv.org/abs/2405.07085)
