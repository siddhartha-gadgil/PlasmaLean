# Mirrors and particle reversals for the same Hopf wall

For the analytic Euclidean vacuum collar constructed from a Hopf torus, no projection pole produces a spatial minimum of magnetic strength on the marked wall. Each fixed field even has a whole neighbourhood of that wall free of such minima. An irrational wall nevertheless gives a quantitative particle result. On one fixed shell and for a specified thermal birth law, a fraction at least \(c(k+1)^{-3}\) completes \(k\) positive–negative–positive guiding-centre cycles by time \(C(k+1)^2\). The constants depend on the device, birth law and species. The proof uses low-energy particles and a regular segment of one field line.

## The second derivative at a full critical point

Use the unit round \(S^3\subset\mathbb R^4\), a pole \(p\) off an embedded Hopf torus \(W\), and \(g(X)=1-p\cdot X\). Stereographic projection gives the Euclidean metric \(g^{-2}g_{\rm round}\). A Euclidean similarity changes only the constant length scale. The induced round metric of a Hopf torus is intrinsically flat. Its period-normalized harmonic one-form \(\alpha\) is parallel with a constant length \(C>0\) in this metric. Harmonicity of one-forms on a two-dimensional surface is conformally invariant. Impose the vacuum Cauchy data \(B^\flat|_{TW}=\alpha,\ B\cdot\nu=0\). Thus \(S=|B|=Cg\) everywhere on \(W\). The proof below uses only this wall data, curl freedom, and smoothness of the collar. [Conformal wall construction](conformal-wall.md) · [Pinkall, *Hopf tori in \(S^3\)*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pinkall.pdf)

Let \(n\) be either round unit normal to \(W\) within \(S^3\), let \(T\) be the round unit tangent in the field direction, and let \(k=\langle\nabla^{S^3}_T T,n\rangle\). The Euclidean unit vectors are \(\nu=gn,\ b=gT\) in these coordinates. Tangency and vacuum curl freedom give
\[
\partial_\nu \log S = \langle\nabla^{E}_{b}b,\nu\rangle = k_E.
\]
Indeed \((B\cdot\nabla)B=\nabla(S^2/2)\). The change-of-metric formula for \(g^{-2}g_{\rm round}\) gives \(k_E=gk-p\cdot n\). The normal derivative in the first equality is that of the actual three-dimensional vacuum solution.

At a full spatial critical point, \(p=qX+s n\), where \(q=p\cdot X,\ s=p\cdot n\) and \(q^2+s^2=1\), by tangential criticality of \(S\). Normal criticality then says \(s=gk\). Use a unit-speed intrinsic round-wall geodesic through \(X\) tangent to \(T\). Its Euclidean four-space acceleration at this point is \(-X+kn\), so
\[
\frac{d^2}{d\ell_{\rm round}^2}S=C(q-sk)
=C\left(q-\frac{1-q^2}{1-q}\right)=-C .
\]
The physical Hessian evaluated on the Euclidean unit direction \(b\) therefore equals \(-Cg^2<0\). At a critical point the second derivative is independent of the acceleration of the test curve. Every marked-wall point has either \(\nabla S\ne0\) or \(\mathrm{Hess}_E(S)(b,b)<0\). This open condition holds on a two-sided collar by compactness, since \(S\) is positive there. The collar width can depend on the fixed field.

The same conclusion holds after any ambient Möbius transformation of \(S^3\) that gives a regular Euclidean image. Composing with the projection is equivalent to projecting from the inverse image of infinity followed by a Euclidean similarity. The obstruction also holds for any regular change of the base curve through Hopf tori. It leaves open magnetic wells deeper in a separately established continuation of the field.

## Along-line mirrors on the irrational wall

For the family \(\chi(\lambda)=\pi/2+\delta\cos(2\lambda)\), put
\[
U(\lambda)=(\cos(\chi/2), e^{i\lambda}\sin(\chi/2)),\qquad
X=e^{i\alpha}U(\lambda),\qquad A_p=\max_\lambda|\langle p,U(\lambda)\rangle_{\mathbb C^2}|.
\]
Varying the common phase gives \(\max_W p\cdot X=A_p,\ \min_W p\cdot X=-A_p\). Pole separation gives \(A_p<1\). At \(\lambda=\pi/4,5\pi/4\) the two vectors \(U\) are orthonormal, hence \(A_p\ge1/\sqrt2\) for every pole. For any irrational winding certified by the conformal marking, the field line is a positive time change of a straight irrational line on the flat torus. Both half-orbits are dense. On each such line,
\[
\frac{\sup S}{\inf S}=\frac{1+A_p}{1-A_p}\ \ge\ 3+2\sqrt2 .
\]
The extrema can be approached without being attained on a particular line. For \(p=(0,1)\) and \(|\delta|<\pi/2\), \(A_p=\sin(\pi/4+|\delta|/2)\). In the rational limit one cannot use density to convert the surface range into a range on each field line. [Wall transform and twisting](hopf-twist.md)

## A finite set of actual reversals

Fix one of these irrational walls, a nonzero charge \(q_e\), a mass \(m>0\), and \(k\ge1\). On one dense field line choose a regular strength level strictly between its infimum and supremum, using the one-dimensional Sard theorem for its smooth arclength parametrization. Choose a point below that level. The connected below-level segment through it has finite endpoints on both sides, since both half-orbits return above the level. The two endpoint derivatives in arclength are nonzero. At any fixed \(M>0\) the zero-drift equations
\[
X'=Vb,\qquad mV'=-M b\cdot\nabla S
\]
have an exactly periodic bounce in this segment at energy \(M\) times the chosen level. Travel time is finite by integrability of the inverse square root at the two simple turning points. Each reversal is transverse in \(V\).

For the static nonrelativistic first-order vacuum guiding-centre equations, put \(v_\parallel=\eta V,\ \mu=\eta^2 M,\ \tau=\eta t\), with \(\eta>0\). In the variables \(X,V,\tau\) the actual equations become
\[
X'=Vb+\eta\frac{MS+mV^2}{q_e S^2}\,b\times\nabla S,\qquad
mV'=-M b\cdot\nabla S .
\]
The vacuum identity \(\operatorname{curl} b=b\times\nabla\log S\) gives this formula, including \(B_\parallel^*=S\). These equations preserve both \(M\) and \(h=S+mV^2/(2M)\) exactly.

**A compact family of regular bounces.** Extend the chosen arclength segment slightly beyond both endpoints, so the two ends have \(S>h\) with strict margins. The extended arc is embedded. Self-intersection of an integral curve would make it periodic, whereas its two half-orbits here are dense on an irrational torus. A sufficiently small transverse disk and the finite \(b\)-flow give an embedded flowbox \(X(s,a)\) containing the whole extended segment, with \(s\) arclength and \(a\) two transverse coordinates. Local invertibility follows from transversality. Injectivity on a uniform thin disk follows by compactness and injectivity on the central finite arc. A later return of the long field line outside this parametrizing interval is irrelevant.

The box can be placed strictly on a specified plasma side. Move the central starting point slightly into that side while holding the arclength interval fixed. The entire displaced \(b\)-arc stays on that side by uniqueness, stays within the collar by continuous dependence, and has positive clearance on this compact interval. Its simple mirrors and end barriers persist. Start a smaller flowbox about the displaced arc. Shrink the transverse disk and the interval of \(h\) so each nearby frozen line has exactly two simple roots surrounding the chosen segment, with \(S<h\) between them and \(S>h\) at both flowbox ends. This follows from the implicit function theorem at the roots and strict compact margins away from them. Keep \(M\) in a compact subinterval of \((0,\infty)\).

The frozen periodic orbits in this box form a smooth family with parameters \(a,h,M\). At the left turning point \(V=0,\ V'>0\), the zero-velocity section is transverse. Its first full return period \(P(a,h,M)\) is smooth and bounded above by \(P_{\max}<\infty\) on a smaller compact parameter box. This follows by smooth ODE dependence and transversality of return. Starting the phase there, elapsed frozen time divided by \(P\) defines a smooth circle coordinate \(\vartheta\) on the union of the orbits, including the two turning sections. Frozen time reversal gives \(V>0\) on \(0<\vartheta<1/2\) and \(V<0\) on \(1/2<\vartheta<1\). The work is in phase space; the arclength integral alone would appear singular at a turning point.

**How long the actual particles stay.** Choose a smaller transverse launch box a distance \(d>0\) from the edge of the compact family. On the latter family, the scaled true vector field differs from the frozen one by \(\eta Y\) with \(Y\) smooth and bounded. There are finite constants \(C_a,C_\vartheta\), increased to at least one, such that
\[
|a'|\le C_a\eta,\qquad
\vartheta'\ge P_{\max}^{-1}-C_\vartheta\eta.
\]
These follow by applying the actual vector field to the coordinate functions. The angle inequality uses local lifts of a period-one phase and is independent of the chosen lift. Take \(\eta\le 1/(2P_{\max}C_\vartheta)\). The orbit stays in the box for all \(0\le\tau\le d/(2C_a\eta)\): the exact energy bars escape through the two arclength ends, \(M,h\) are fixed in their bands, and integration of \(|a'|\) retains a transverse margin. Compactness then continues the ODE throughout this interval. The lifted phase increases at speed at least \(1/(2P_{\max})\). Crossings at phases 0 and \(1/2\) have the indicated opposite signs; their transverse accelerations persist from the simple-root condition. A launch box in a positive-\(V\) phase sector therefore gives \(k\) complete positive–negative–positive cycles by scaled time \(2P_{\max}(k+1)\) whenever that time fits within the interval.

**A probability on a fixed device.** Fix the field, physical length and field units, species, and a finite-volume plasma shell \(D\) containing this flowbox with positive clearance. For a concrete law, sample position uniformly on \(D\) and independently take an isotropic Maxwellian at any fixed positive temperature. The initial continuum of positions in the launch box has positive volume. By shrinking it, choose positive intervals \([M_1,M_2]\) and \([V_1,V_2]\) such that all these positions and velocities lie within the preceding launch margins. Fix a positive \(\kappa\) below the smallness threshold and \(d/(4C_aP_{\max})\). For each \(k\ge1\) set \(\eta=\kappa/(k+1)\). The actual cohort uses
\[
v_\parallel\in\eta[V_1,V_2],\qquad \mu\in\eta^2[M_1,M_2].
\]
The physical time is at most \(2P_{\max}(k+1)^2/\kappa\). At a position \(x\), velocity-space volume after integrating the gyro-angle is \(2\pi S(x)\,d\mu\,dv_\parallel/m\). The factor \(S\) is positive on the launch patch and the Maxwellian density has a positive lower bound on the bounded velocity region used for all \(k\). Thus the cohort has probability at least \(c\eta^3=c\kappa^3/(k+1)^3\), with a fixed \(c>0\). The same conclusion holds under any normalized whole-device birth law with a uniform positive density near zero velocity over this patch, with its own constant. For an extension beyond the specified collar, such a spatial birth law is an additional assumption.

These are all-birth guarantees on each chosen shrinking cohort. Physical energy is \(O((k+1)^{-2})\). The estimates give neither an energy threshold independent of \(k\) nor all-time confinement of one positive-measure cohort. They concern the first-order guiding-centre model and supply no finite-Larmor-radius comparison with the full Lorentz flow.
