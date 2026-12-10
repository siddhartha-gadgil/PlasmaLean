# A first-impact lower bound on deposited energy at the N-220 wall

A stationary incident flux changes when a material boundary starts absorbing. There is nevertheless a positive interval on which an outward cone at **each** wall point comes directly from the initial hot population. The magnetic flight gives a per-area dose bound on that interval. Summing simultaneous hits over the repeated device gives a whole-vessel obstruction for a fixed cumulative energy allowance.

## A first-flight cone at each material point

Use full nonrelativistic particle motion, mass \(m>0\) in kg, charge \(q\) in C, speed in m/s, and temperature energy \(\Theta\) in joules. Assume that classical characteristics describe the incident trace. In the starting collar suppose one component of the nonnegative initial density dominates \(\lambda M(v)\), where

\[
 M(v)=n(m/2\pi\Theta)^{3/2}\exp[-m|v|^2/(2\Theta)],\qquad 0<\lambda\le1 .
\]

The homogeneous hot Maxwellian has \(\lambda=1\); the smooth three-shell hot tag has \(\lambda=1-A|w_2|\) relative to its middle Maxwellian. Assume, on the selected trajectories, free Lorentz transport, or a nonnegative gain term and a removal rate bounded by \(\nu\) in \(\mathrm s^{-1}\). This also counts the unscattered part of a finite-rate jump model with that upper bound on its total event rate. The associated survival factor is at least \(e^{-\nu t}\).

Let a smooth real function \(g\) be positive on the plasma side, vanish on the wall, and satisfy \(1\le|\nabla g|\le G,\ \|D^2g\|_{\rm op}\le K\) in a neighborhood reached within path length \(h\) of the wall. Take \(g\) in metres, \(h\) in metres and \(K\) in \(\mathrm m^{-1}\). The hot initial lower bound holds throughout that interior collar. A smooth compact embedded wall always permits an inward signed-distance function on a sufficiently small common collar, with \(G=1\). The N-220 graph gives a second explicit choice below.

First take \(E=0\) and \(|B|\le B_*\) in the collar. Put \(\omega=|q|B_*/m\). At a wall point \(y\) and time \(t\), select velocities

\[
 v_0\le |v|\le v_1,\qquad v\cdot n(y)\ge c|v|,\qquad 0<c<1,\quad 0<v_0<v_1 .
\]

Here \(n\) is the outward normal. A uniform flight time is

\[
 \tau=\min\left\{h/v_1,\ c/(K v_1+G\omega)\right\}.
\]

The second entry may be infinite if its denominator vanishes. Trace the Lorentz trajectory backward from \((t,y,v)\), and put \(D(u)=g(X(t-u))\). One has \(D(0)=0,\ D'(0)=|\nabla g(y)|v\cdot n\ge c|v|\). Speed stays constant and the traveled distance is at most \(v_1u\). While in the collar,

\[
 |D''|\le K|v|^2+G\omega|v|,\qquad
 D(u)\ge |v|u[c-(K v_1+G\omega)u/2]\ge c|v|u/2 .
\]

For \(0<t\le\tau\) this strict inequality excludes a previous wall crossing on \([0,t)\), and the path-length bound keeps the calculation in its stated neighborhood. Along that first flight the incident distribution satisfies \(f^+(t,y,v)\ge\lambda e^{-\nu t}M(v)\). No boundary return or emission is used to supply these particles.

Suppose the material retains at least fraction \(\alpha\) of the selected incident kinetic energy, after accounting for reflection and any immediate re-emission. These retained energies contribute additively to the chosen deposition observable. For an observable that subtracts other cooling, radiation or delayed release, subtract an independently bounded amount for those terms. Write \(x_i=mv_i^2/(2\Theta)\), \(P(x)=e^{-x}(1+x+x^2/2)\) and put

\[
 Q_0=2n\Theta\sqrt{\Theta/(2\pi m)},\qquad
 C_{\rm hit}=\alpha\lambda Q_0(1-c^2)[P(x_0)-P(x_1)].
\]

Then the deposited power density is at least \(C_{\rm hit}e^{-\nu t}\) on \(0<t\le\tau\), in \(\mathrm{W\,m^{-2}}\). Indeed the angular integral of \(\cos\theta\) supplies the fraction \(1-c^2\) of the outward hemisphere, and the energy-flux radial integral has normalized density \(x^2e^{-x}/2\). For any pulse duration \(T>0\) the selected cumulative deposited energy per area obeys

\[
 D_{\rm dep}(T,y)\ \ge\ C_{\rm hit}
 \begin{cases}(1-e^{-\nu b})/\nu,&\nu>0,\\ b,&\nu=0,\end{cases}
 \qquad b=\min(T,\tau).
\]

This statement counts each of these particles only once. A predeclared local or patch dose allowance below the bound fails. A pointwise-in-time peak flux cap also fails if the lower bound exceeds it on any interval. The project's finite-pulse predicate uses wall heat flux and wall temperature at every time. A separate cumulative allowance must specify area and units, or follow by integrating a prescribed flux cap. [Formal wall clauses](../../../PlasmaLean/Theory/Contract/FinitePulse.lean) · [Initial half-range power and surface energetics](kinetic-audit.md)

**Bounded electric fields.** For a resolved sheath or time-varying field with \(a_E=|q|\|E\|_\infty/m\) in the collar, fix a speed increment \(\Delta>0\) and let \(V=v_1+\Delta\). It suffices to shorten \(\tau\) to the minimum of \(h/V,\ \Delta/a_E\), and \(cv_0/[KV^2+G(a_E+\omega V)]\), with zero denominators interpreted as infinite. The initial speed on the backward flight is at most \(|v|+\Delta\); the same proof gives the displayed flux and dose multiplied by \(\exp[-m(2v_1\Delta+\Delta^2)/(2\Theta)]\). This estimate allows self-consistent fields when the characteristic and field hypotheses hold for that solution. A volume \(L^2\) estimate alone supplies no pointwise bound in the collar. Velocity diffusion with infinitely many small deflections, field discontinuities with singular impulse, and a depleted initial loss cone need different flight estimates.

## Applying the bound to the physical wall

For the one-metre N-220 minor reference length, write \(s=R_{\rm maj}\phi\) for physical centerline arclength, \(r=\sqrt{(R-R_{\rm maj})^2+z^2}\), \(\theta=\arg(R-R_{\rm maj}+iz)\), and \(W(\theta,s)\) for the actual wall radius. Choose \(g=W-r\). The gradients of \(r,\theta,s\) are mutually orthogonal wherever used, hence \(|\nabla g|\ge1\). The fixed Fourier prescription gives \(W\to1\,\mathrm m\) in \(C^2(\theta,s)\) on a cell and \(R_{\rm maj}\to\infty\). On \(0.95\le r\le1.05\,\mathrm m\), the Euclidean norms of the first and second derivatives of \(\theta,s\) stay bounded uniformly in the number of cells. In cylindrical orthonormal coordinates their gradient norms are \(1/r,R_{\rm maj}/R\) and their Hessian norms are bounded by \(\max(r^{-2},(rR)^{-1}), R_{\rm maj}/R^2\). The Hessian norm of \(r\) is at most \(\max(1/r,1/R)\). Consequently, for all sufficiently small amplitudes the actual walls satisfy

\[
 0.99\le W\le1.01\,\mathrm m,\qquad G\le1.02,\qquad K\le2\,\mathrm m^{-1}.
\]

Since \(r\) is distance to the centerline circle, a path of length \(h=0.02\,\mathrm m\) from this wall stays in the annulus. The period-normalized filled vacuum field converges on a full cell to the straight guide in physical strength. This includes the wall by smooth fixed-cell Neumann estimates for the finite Fourier graph. With a 5 T guide normalization we may impose \(B_*=5.2\,\mathrm T\) for sufficiently small amplitude. These are asymptotic bounds within the original family. No numerical upper threshold on the allowed amplitude for all these conditions is supplied. [N-220 physical graph, embedding and vacuum field, §2](../2026-12-09-shaped-wall/05_final_manuscript.md)

As a nominal example take \(n_D=n_T=5\times10^{19}\,\mathrm{m^{-3}},\ \Theta=10\,\mathrm{keV}\), \(q_D=q_T=e\), \(E=0,\ \nu=0,\ \lambda=1\). Select \(c=1/2,\ x_0=1,\ x_1=4\). The cone and speed band carry \(0.511196\ldots\) of the unattenuated full Maxwellian energy flux. This ion example uses nonrelativistic speeds. The following conservative values omit electrons entirely. [CODATA deuteron and triton masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48) · [SI elementary charge](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=44)

| Species | Certified first-flight duration using the stated inequalities | First-hit power per unit area before material retention |
|---|---:|---:|
| D | \(1.90\) ns | \(>22.6\ \mathrm{GW\,m^{-2}}\) |
| T | \(2.85\) ns | \(>18.4\ \mathrm{GW\,m^{-2}}\) |

By \(2.85\) ns these two first-hit populations alone deliver more than \(95\ \mathrm{J\,m^{-2}}\) multiplied by their common minimum retention \(\alpha\). Each species is integrated only over its own certified interval. With unequal retention, multiply the corresponding row's power times its duration separately. The common hot factor \(\lambda\), when smaller than one, scales these bounds linearly.

For the full device the dimensionless wall radius \(\rho=W/\ell\) has longitudinal mean one at each \(\theta\) and the packet certificate gives \(\rho<2.1536\). Here \(\ell\) is the physical minor reference length and the dimensionless arclength \(\sigma=s/\ell\) has period \(2\pi N\). The surface element satisfies

\[
 |\partial_\theta X\times\partial_\sigma X|
 =\ell^2\sqrt{(\rho^2+\rho_\theta^2)(1+\rho\cos\theta/N)^2+\rho^2\rho_\sigma^2}
 \ \ge\ \ell^2\rho(1-2.1536/N).
\]

Thus \(|\partial\Omega|\ge4\pi^2\ell^2(N-2.1536)\). The necessary \(N\ge1{,}013{,}916{,}310\) and \(\ell=1\,\mathrm m\) give area above \(4.00\times10^{10}\,\mathrm{m^2}\). Throughout the sufficiently small-amplitude subfamily obeying the stated flight bounds, the ion contribution exceeds **\(3.80\alpha\ \mathrm{TJ}\)** by \(2.85\) ns. More generally the bound grows like \(N\) at fixed positive density, width of the hot collar, retention and flight duration. Every finite **whole-device** cumulative deposited-energy allowance kept fixed as \(N\to\infty\) therefore excludes this uniformly populated asymptotic sequence for all sufficiently large \(N\). A per-area allowance or an allowance increasing with device size has a different comparison. This conclusion counts separate initial particles near different wall points. It does not require a particle to make a toroidal circuit. [Packet envelope, cell count and physical size](vessel-pulse-inventory.md)

The earlier thermal-window calculation bounds the fraction of *core births* crossing specified gaps, and the stationary kinetic audit evaluates a prescribed Maxwellian material trace. The present inequality starts from a populated wall collar and remains valid after changing the wall to partial or full absorption for as long as the certified first flights last. Elastic specular reflection has \(\alpha=0\); density at rest adds no kinetic deposition. A boundary layer that already depletes the hot population before the pulse can lower \(\lambda\). [Earlier prompt-loss experiments](thermal-window.md) · [Hot-plus-rest distributions and weak bulk estimates](rest-population.md)
