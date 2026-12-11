# A stationary canonical harmonic reduces wall heat at fixed bulk moments

| Field | Value |
| --- | --- |
| ID | N-405 |
| Kind | Positive stationary Vlasov–Maxwell slab, strict variational improvement and sharp first-harmonic bound |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-290 occupation constraint, N-350 canonical slab invariants and gyrotropic pressure carriers, N-392 pitch-dependent filling principle, N-402 all-depth stress tests |
| Requires | A straight constant tangent guide, zero electric field, specular planes, collisionless kinetics and adjustable slab width. The strict comparison uses a common finite electron momentum cutoff. The pressure-loading example uses additional momentum support for its energetic shells. |
| Produces | A smooth stationary nongyrotropic electron population below the minimum heat of any gyrotropic trace with the same count, occupation ceiling and cold momentum cutoff. A separate neutral slab supports uniform scalar pressures through 535000 Pa with gross incidence below 596 W/m² at both walls. |
| Status | The Bessel moment identification, analytic independence, occupation construction, angular optimization and physical slab are manuscript results. Ten Lean theorems check the level identity, odd component, packet system, strict saving, variational dual attainment, angular cuts and operating margins. |
| Last updated | 11 December 2026 |

A perturbation of the wall trace can be produced by a distribution which is stationary **at every depth**. One cosine of canonical momentum changes the heat carried to both material planes while leaving electron number, current, scalar pressure and normal stress independent of position. At a fixed finite cold momentum cutoff, this gives strictly lower incidence than the optimal gyrotropic fill at the same count. A separate calculation for a half-occupied radial population gives the sharp long-wavelength single-harmonic leverage of **3.1265…%** relative to its own homogeneous heat. These percentages do not quantify the strict gain over the optimal gyrotropic fill. [Gyrotropic filling bound](shaped-wall-gyrophase-density.md) · [Existing Fourier interpolation between slab reservoirs](shaped-wall-gyrotropic-isobaric-slab.md)

## The wall observable and the equilibrium moments

Write \(B=B_0e_z\), \(r=|\boldsymbol p|\), \(t=(p_x^2+p_y^2)^{1/2}\), \(p_x=t\cos\phi\), \(p_y=t\sin\phi\), \(z=|p_z|/r\), \(K=mc^2(\gamma-1)\) and \(v=p/(m\gamma)\). In the nonzero guide \(p_y+qB_0x,\ t,\ p_z\) are invariant along flights and at specular reflections. Consider a distribution
\[
 f=\bar f(r,z)+F(r,z)\cos[\lambda(p_y+qB_0x)],\qquad \lambda>0 .
\]
It is stationary and specular at both planes. The common pitch measure after integrating gyrophase and both parallel signs is \(d\mu=4\pi r^2\,dr\,dz\), \(0<z<1\). Write \(L=\lambda t\), \(S=p\cdot v/3\), and \(C=Kt/(\pi m\gamma)\), the one-way gyrotropic energy cost. Four kernels of \(F\,d\mu\) govern the number, transverse current, scalar pressure and gross incident energy:
\[
 A=J_0(L),\qquad B_1=\frac{tJ_1(L)}{m\gamma},\qquad
 D=S J_0(L),\qquad H=C\,\frac{\sin L}{L}.
\]
Number, pressure and heat have the spatial cosine factor. Current along \(e_y\) carries \(-q\sin(\lambda qB_0x)\). The normal stress has the same cosine kernel \(B_1/\lambda\); both remaining currents vanish by parity. Indeed, gyrophase averaging \(\cos(L\sin\phi)\) gives \(J_0(L)\), differentiation gives \(J_1\), and integration by parts gives the average \(\langle\cos^2\phi\,\cos(L\sin\phi)\rangle=J_1(L)/L\). On the incident semicircle the substitution \(s=\sin\phi\) instead yields \(\langle(\cos\phi)_+\cos(L\sin\phi)\rangle=\sin L/(\pi L)\). If the integrals against \(A,B_1,D\) vanish then all the designated bulk moments are constant in \(x\). A negative heat integral reduces incidence at both planes \(x=0,W\) when \(W=2\pi k/(\lambda |qB_0|)\) for a positive integer \(k\). Momentum-dependent canonical equilibria underpin standard inverse Vlasov–Maxwell constructions; the fourth moment here is the physical one-way wall power. [Bessel angular representation](https://dlmf.nist.gov/10.9) · [Bessel recurrences](https://dlmf.nist.gov/10.6) · [Allanson et al. on the inverse equilibrium problem](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/from-onedimensional-fields-to-vlasov-equilibria-theory-and-application-of-hermite-polynomials/2CDFCEE5FBB9E0591821701402F32EC3)

## Strict improvement over the gyrotropic cold optimum

Impose the same \(r\le R\), spin density cap \(g\), and count \(0<n<4\pi gR^3/3\) on every competitor. The sharp gyrotropic minimizer fills the sublevel \(C<C_*\) at \(g\); existence and uniqueness of the cost level follow from its continuous strictly growing volume at intermediate levels. The usual subtraction of \(C_*\) in the cost difference proves minimality, with no prescribed pressure needed in this minimization. Its regular boundary has an open arc with \(0<t<r<R\). In the new construction the three vanishing harmonic moments preserve number, current and pressure at all depths. The initial band opening below even preserves the optimum's radial distribution.

Put \(a=\pi C_*/c^2>0\). On the boundary \(t(1-1/\gamma)=a\), hence \(1/\gamma=(t-a)/t\). As \(r\) ranges along the arc, \(t\) ranges over an open interval. Up to nonzero constant factors the boundary kernels become
\[
 J_0(\lambda t),\quad (t-a)J_1(\lambda t),\quad
 \left[\frac{t}{t-a}-\frac{t-a}{t}\right]J_0(\lambda t),\quad
 {\rm sinc}(\lambda t).
\]
Choose any sufficiently small nonzero \(\lambda\) that \(J_0(\lambda a)\ne0\). These four functions are linearly independent on that arc. Any dependence extends as a meromorphic identity in \(t\). At \(t=a\) only the third term has a pole, with nonzero residue. After it is removed, the odd part from \(-aJ_1(\lambda t)\) forces the second coefficient to vanish. Finally \(J_0(\lambda t)\) and \({\rm sinc}(\lambda t)\) have the same constant and different quadratic Taylor coefficients, \(-\lambda^2/4\) and \(-\lambda^2/6\). This proves the asserted rank for exact massive relativistic kinematics.

Choose four arc points with invertible evaluation matrix. Narrow disjoint radial intervals about them give an invertible matrix also for any sufficiently concentrated smooth packet averages around the four points. Write the boundary as \(z=z_0(r)\) on these intervals. Across \(|z-z_0(r)|<\epsilon\) set the original fill to \(g/2\). At fixed \(r\) this removes and adds equal mass because \(dz\) is the pitch measure. The open bands preserve count and all radial moments. Their gyrotropic cost increases by at most \(C_1\epsilon^2\): inside them \(|C-C_*|=O(\epsilon)\) and their volume is \(O(\epsilon)\).

In each band put a smooth packet with an even transverse cutoff in \((z-z_0(r))/\epsilon\), supported in its middle half, and the selected radial bump. The four moment columns divided by \(\epsilon\) converge to the invertible boundary-packet matrix, by integration in stretched pitch. Solve this normalized matrix system with right side \((0,0,0,-1)\). Its coefficients stay bounded as \(\epsilon\) shrinks. Multiplying by a fixed positive factor \(\eta\) small enough that the resulting \(|F|\le g/2\) everywhere preserves \(0\le f\le g\) for **every** position and gyrophase. Its negative wall-power coefficient equals \(-\eta\epsilon\). For small enough \(\epsilon\), this dominates \(C_1\epsilon^2\), proving a strictly smaller heat than the sharp constrained gyro optimum at the same count.

The background may be made smooth while retaining the strict result. Fix \(\epsilon\) giving a strict gap. Slightly contract the background support towards \(p=0\), preserving its occupation ceiling, and convolve with a still smaller smooth nonnegative radial kernel so its support stays inside \(r<R\). The open \(g/2\) neighborhood of the four harmonic packets still contains their supports with constant background after sufficiently small contraction and convolution. Restore the small missing count in an open compact gyrotropic patch of originally unoccupied momenta away from these packets and the outer cutoff. The background heat and pressure changes can be made arbitrarily small, and the three harmonic moments stay exactly zero. This gives a smooth, bounded, positive occupation with the prescribed count. The strict inequality is against every gyrotropic competitor at that *same cutoff*. No uniform numerical size of this strict gap is claimed.

## How much can a single mode move in a half-occupied radial population?

Take a homogeneous smooth radial reference \(F_0(r)\le g/2\) of compact support away from zero. On each radius preserve count and normal stress separately. Put \(s=\sqrt{1-z^2}\) and \(\ell=\lambda r\). Seek \(F=-F_0 U_\ell(z)\) with \(|U_\ell|\le1\). The two constraints are zero moments against \(J_0(\ell s)\) and \(2sJ_1(\ell s)/\ell\); the latter has the continuous limit \(s^2\) at zero. The change in one-way heat uses \(s\,{\rm sinc}(\ell s)\). Thus the limiting linear optimization maximizes \(\int_0^1sU\,dz\) at \(\int U=\int z^2U=0\). In this limit put
\[
 u=(\sqrt5-1)/4,\qquad v=(\sqrt5+1)/4,\qquad
 U=2{\bf1}_{[u,v]}-1 .
\]
Then \(v-u=1/2\) and \(v^3-u^3=1/2\), the two exact constraints. To prove optimality, subtract from \(s\) its secant as a function of \(z^2\) through the two cut points. The integrals of this affine function against every feasible \(U\) vanish. Strict concavity puts the residual above zero between the cuts and below zero outside, so the displayed \(U\) takes its maximizing sign everywhere. Its value divided by the original \(\int_0^1s\,dz=\pi/4\) is
\[
 \frac{\sqrt{10+2\sqrt5}-\sqrt{10-2\sqrt5}}{2\pi}-\frac15
 =0.031265669\ldots .
\]
Here \(u=\cos72^\circ,\ v=\cos36^\circ\), or the same expression follows by integrating \(\sqrt{1-z^2}\) at the algebraic cut points. The first radical exceeds 3.8042, the second is below 2.3512, and these rational estimates already give more than 3%.

For small positive \(\ell\), move the two cut points by the implicit-function theorem to enforce the two actual Bessel moments exactly. The Jacobian columns at zero are \(-2(1,s(u)^2)\) and \(2(1,s(v)^2)\), with nonzero determinant. This choice works smoothly over the radial band. One can smooth the angular jumps, using the same two free cut points and the invertible Jacobian to retune the constraints. The resulting occupied smooth band can save more than **3% of its own original heat**, below the cap and with all-depth moments unchanged. For sharpness of the *limit*, the secant dual certificate persists as an upper bound up to \(o(1)\), because the two kernels and objective converge uniformly on \(0\le z\le1\) and \(|U|\le1\). The comparison is for the single harmonic with this specified headroom and per-radius constraints, not a bound for all distributions.

## A stationary pressure interval at the operating wall cap

The following bound on absolute heat comes from the shape of the cold pitch fill. It does not use a 3% reduction of an optimal distribution. Take \(n_e=1.67\times10^{22}\ {\rm m^{-3}}\), \(n_D=n_T=n_e/2\). A gyrotropic nonrelativistic trial fills \(r^3\sin\theta<r_*^3\) at \(g\), where \((2\pi^2/3)g r_*^3=n_e\) and \(\theta\) is measured from the guide. Its power is \(8/\pi^2\) times that of the filled sphere, by the N-392 quadrature. Beyond \(r=10r_*\), the two polar caps have total solid angle at most \(4\pi(r_*/r)^6\), so truncation loses at most \(2/(1000\pi)<0.00064\) of the number. Dilate these retained momenta by the cube root of the full-to-retained count ratio. The number is restored at fixed occupation, the nonrelativistic power grows by at most \((1-0.00064)^{-2}\), and the resulting outer cutoff \(R<10.01r_*\) is finite. Relativistic kinetic energy and speed only decrease the trial power. In SI units the bound is
\[
 Q_e\le593\left(\frac{1.67}{1.505}\right)^2
            \frac8{\pi^2}(1-0.00064)^{-2}
 <593\ {\rm W/m^2}.
\]
The sharp gyro minimum at this \(n_e,R\), and the strict canonical improvement just constructed, are consequently below 593 W/m². This cold cutoff is below \(7.3\times10^{-26}\ {\rm kg\,m/s}\). The cold electron pressure temperature is below 0.1 eV. Give the two ion species smoothed low-energy radial balls with their own counts and combined incidence below 1 W/m². These species, the electron background and the electron harmonic have zero currents and position-independent counts and scalar pressures.

For each target \(480653\le P\le535000\) Pa, mix each species with its own homogeneous gyrotropic field-parallel shell, of full species count, to obtain the common raw pressure per particle \(P/(2n_e)<100\) eV. Even the lowest target is above 89 eV, well above the cold values. These shells may extend beyond the cutoff of the *cold* optimization. Use the N-350 pair \(M<|p_z|<2M,\ p_\perp=O(M^{-1/2})\). Choose its phase volume and smooth amplitude to respect \(g\). Its mean pressure grows like \(M\), so the required fraction is \(O(M^{-1})\) uniformly over the stated interval. Its wall energy incidence per full-count particle is at most \(c^2|p_x|\) and its contribution can be made arbitrarily small. Reserve 1 W/m² for all shell contributions and retain the strict cold margins. Both commensurate material planes then measure **less than 596 W/m²**. The mixture is locally neutral, has zero total current and a constant exact scalar pressure throughout the slab. Each target gives a stationary collisionless member in the straight guide. A hotter core, curvature, sustained reactions and the original shaped-wall transform remain separate device requirements. [Gyrotropic pressure carriers and wall power](shaped-wall-gyrotropic-isobaric-slab.md) · [Lean algebra and numerical margins](../../PlasmaLean/Design/CanonicalHarmonic.lean)
