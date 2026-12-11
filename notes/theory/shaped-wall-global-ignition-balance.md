# How much of a staged burn must compensate the outer gas at ignition?

| Field | Value |
| --- | --- |
| ID | N-387 |
| Kind | Global force obstruction from a Neumann problem and the specular kinetic moment ledger |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-275 perfectly conducting specular vessel and reaction law, N-348 kinetic trace balance, N-381 Maxwell stress test, N-383 staged source calibration, N-384 hot curvature and low-energy reaction bounds, N-385 spatial curvature comparison |
| Requires | The original hot core with unit BGK rate, the staged reservoirs with stationary rates, the passive harmonic launch, specular charged reflection, a perfectly conducting tangent magnetic wall and the global initial moment traces below |
| Produces | A geometry-independent lower bound on compensating volume, a smooth family with no homogeneous tritium-free plateau that fails scalar equilibrium at every size, and a weak electromagnetic test of the actual gas-wide mean pressure |
| Difficulty | Connecting an interior pressure measurement to the whole gas through the physical wall while retaining the actual source derivatives |
| Status | Manuscript derivation of the Neumann probe and kinetic identities. Lean checks its forcing compatibility and boundary traction, the pointwise source estimates, the integration over the actual gas-volume measure and the operating discrepancy. |
| Last updated | 11 December 2026 |

Consider a shaped-wall launch whose pressure and initial rate of pressure rise agree everywhere, including the reacting core. With the staged spectra of N-383, the volume used for the hot-fuel exchange and its rate ramp must be at least **\(0.119/8.46\), about 1.4%, of the inactive gas volume**. The necessary fraction is independent of vessel size, of the number of separate fuel-free regions and of their widths. A smooth choice with 50% ordinary hot gas, 0.3% exchange/ramp and 49.7% inactive gas fails on every positive operating interval beginning at ignition. The charged wall population and core are the specified ones. [Staged reservoirs](shaped-wall-staged-pressure-production.md) · [Local pressure curvature](shaped-wall-fuel-buffer-curvature.md)

## A pressure measurement extending to the conductor

Let \(\Omega\) be the bounded, smooth, connected gas domain, \(V=|\Omega|\), and let \(\phi\) be a smooth interior core bump with \(\int_\Omega\phi\,dx=1\). Solve
\[
 \Delta w=\phi-1/V,\qquad \partial_n w=0,\qquad \int_\Omega w=0 .
\]
The divergence data have zero integral. On mean-zero \(H^1(\Omega)\) the gradient form is coercive by the Poincaré inequality. Weak Neumann existence and elliptic regularity on a smooth boundary give a smooth \(w\) up to the boundary. The toroidal handle causes no obstruction for this scalar Poisson problem. The vector \(\xi=\nabla w\) is everywhere tangent to the wall. [Neumann compatibility and variational formulation](https://www.math.iitb.ac.in/~siva/ma51515/chapter6.pdf)

Write \(T_B=(B\otimes B-|B|^2 I/2)/\mu_0\). Integrating the static scalar balance \(\nabla p=\operatorname{div}T_B\) against \(\xi\) gives
\[
 \int_\Omega\phi p\,dx-\bar p = \int_\Omega T_B:D^2 w\,dx,\qquad
 \bar p=V^{-1}\int_\Omega p\,dx .                                           \tag{1}
\]
The boundary work is \(\xi\cdot(pI-T_B)n\), which vanishes since \(\xi\cdot n=B\cdot n=0\). For smooth fields this follows by direct integration. For weak fields require the tangential-test weak equilibrium corresponding to this traction, or the normal stress trace with this property. Merely imposing a distributional equation against compact interior tests supplies no boundary traction for (1). The stationary ideal conductor with the initial harmonic tangent field has \(E\times n=0\) and \(B\cdot n=0\). [Operating material law](shaped-wall-protected-pulse-performance.md) · [Boundary traction identity in Lean](../../PlasmaLean/Design/GlobalIgnitionBalance.lean)

At ignition \(E=0,\ B=H\), with \(H\) a smooth curl-free, divergence-free guide. A finite-energy Maxwell evolution with the conducting boundary and \(\int_0^t\|j(s)\|_{L^2(\Omega)}ds=o(t)\) has \(\|(E,B-H)(t)\|_2=o(t)\). For instance a strong zero-current \(L^2\) trace suffices. Subtract the static guide; the vacuum energy estimate has zero lateral Poynting flux. Thus the pairing of the quadratic perturbation stress with the bounded Hessian of \(w\) is \(o(t^2)\). The linear pairing has the form \(\int (B-H)\cdot G\) for fixed smooth \(G\) on the closed vessel. Faraday's law gives \(-\int_0^t\int E\cdot\operatorname{curl}G\), with the surface term zero by the conductor condition. This too is \(o(t^2)\). Consequently, if equilibrium (1) persists, the increments of core and mean pressure agree through quadratic order. This controls the actual volume mean even if the kinetic second derivative is available pointwise only in the interior. [Linear Maxwell energy estimate](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/nmaxw-skript.pdf)

## The whole-gas kinetic ledger

Use \(w_s=\boldsymbol p\cdot\boldsymbol v_s/3\), lab-frame raw scalar pressure and all retained charged products. Let \(Q=\nu(P_g-p)+R\) be the scalar pressure production due to the common matched BGK target and accepted D–T channel. With \(J_w=\sum_s q_s\int\nabla_{\boldsymbol p}w_s f_s\,d^3p\), integration of the kinetic balance gives
\[
 \bar p(t)-\bar p(0)=\int_0^t\overline{Q(s)+E(s)\cdot J_w(s)}\,ds.           \tag{2}
\]
The magnetic force is perpendicular to \(\nabla_{\boldsymbol p}w_s\). Radial \(w_s\) is unchanged on reflection, so the signed \(w_s v_n\) wall flux is exactly zero at every time with a physical specular trace. This argument differentiates no billiard map. If \(J_w\) is bounded in \(L^2_x\) at startup, \(E=o(t)\) makes the integrated electric contribution \(o(t^2)\). [Weak scalar kinetic moment and specular cancellation](shaped-wall-kinetic-trace-ignition.md)

For clarity about the necessary time traces, assume that \(Q(0,x)=S\) throughout and that
\[
 \int_0^t \big[\overline{Q(s)}-S-s\,\bar g\big]\,ds=o(t^2).
\]
Here \(g\) is the initial derivative of the local source, as evaluated below. A sufficient condition is convergence of \((Q(t)-Q(0))/t\) in \(L^1(\Omega)\) to that derivative. Another is convergence almost everywhere in the gas with a uniformly integrable family of these quotients. Uniform boundedness of the quotients is sufficient on this finite volume. A classical solution regular through the wall with the source and velocity moments converging with their first time derivatives satisfies the condition. The conditional weak result uses only the integrated source trace, the wall flux law and the stated electromagnetic control. Finite energy by itself gives no such nonlinear initial trace. The core probe must also have its N-384 second-order expansion, which is local and is automatic under the corresponding classical interior hypotheses.

It follows from (2) that \(\bar p=p_*+St+\bar g\,t^2/2+o(t^2)\), independently of interior gradients of the spectra. Write \(H_2=p''_h(0)\) for the core. A necessary condition for static equilibrium on a sequence accumulating at ignition is \(\bar g=H_2\). More generally any inactive volume fraction \(c\) with \(g-H_2\le-\delta\) and any active fraction \(a\) with \(g-H_2\le K\), with zero or negative surplus elsewhere, require \(Ka\ge\delta c\). This version uses the separately evaluated source and field traces for the proposed loading and works with disconnected and interleaved regions.

## Source bounds for the actual staged reservoirs

Let \(n_0=5\times10^{19}\ {\rm m^{-3}}\), \(S\) the core pressure rate (in Pa/s), and take seconds as time units. The adopted hot fuel has \(169008<S<315102\). Let \(P'_g\) be the rate of the common target pressure and \(R'\) the derivative of the reaction pressure source at ignition. At the core, \(P'_g\ge0.95 S\) and \(R'\ge-0.18 S\), in the appropriate time units. Thus the nominal core satisfies
\[
 H_2=P'_g-S+R'\ge-0.23 S .
\]
In the ordinary hot background with unit rate \(g=H_2\). All initial distributions are reversal even. Local species counts and energy therefore have zero initial streaming divergence, and the energy gain depends only on local reactions. Their momentum derivatives can be nonzero; differentiating the scalar target with respect to the tilt at rest gives zero by parity. For the scalar reaction moment the streaming part of the initial derivative integrates to zero by simultaneous reversal of both parents. This uses the zero-dipole isotropic conditional emission and the reversal-invariant acceptance. The magnetic force does not rotate a radial hot fuel, and on the inactive support it cannot create an accepted pair by rotation. Smooth stationary rates contribute no \(\dot\nu\). Therefore
\[
 g=\nu(P'_g-S)+R'
\]
with the indicated *local* source derivatives. No spatial derivative of the quench profile enters the whole-gas budget. [Core bounds and initial transport terms](shaped-wall-fuel-buffer-curvature.md)

**Hot exchange.** The two actual parent densities are \(n_0(1+s)M_{D,15}\) and \(n_0(1-s)M_{T,15}\), \(0\le s\le1\), where \(M_{i,\theta}\) is the normalized Jüttner density at \(\theta\) keV. Write \(z=s^2\). The calibrated target has \(\theta=15+z\) keV; the pressure production by reactions is exactly \((1-z)S\). The common exchange rate is \(\nu_A=15S/p_*<10\). On the hot rate ramp use \(s=0\) and \(1\le\nu\le\nu_A\).

On accepted parent momenta \(K_i\le200\) keV. Since the normalization \(Z_i(\theta)\) is increasing, the target-to-original density ratio on this support is bounded by
\[
 e^{200(1/15-1/(15+z))}\le e^z\le1+2z .
\]
The last inequality uses convexity and \(e<3\). Differentiate the bilinear reaction integral. The fuel sinks can only decrease it because the conditional **net** pressure contribution per event is positive. Each BGK increment contributes at most \(2\nu z\) times the old reaction integral. This proves \(R'\le4\nu z(1-z)S\), including both parents. It also bounds the ramp at \(z=0\).

For the energy-matched target, the mean energy per particle \(u_i(\theta)\) satisfies \(u_i'(\theta)\ge1.5\). To see this write \(x=K/\theta\) and \(y=\theta/(m_ic^2)\). The normalized density in \(x\) is proportional to \(x^{1/2}e^{-x}(1+yx)\sqrt{1+yx/2}\). Its mean is at least the untilted gamma mean \(3/2\) by increasing likelihood ratio. In differentiating \(u_i=\theta\,\mathbb E x\), the extra covariance has increasing factors \(x\) and \(yx/(1+yx)+(yx/2)/(2+yx)\), and is nonnegative. In addition \(u_i\le3\theta\). Write \(b'_h\) for the core event number per volume per second. Units in the following per-event comparisons are keV, converted identically to SI. The mixed event count is \((1-z)b'_h\); its mean charged energy gain is at most 4110 keV. Each event removes two parents and adds one alpha. Differentiating \(\sum n_i u_i(\theta)=U\), using \(u_D+u_T\le96\) keV and discarding \(-u_\alpha\), gives \(P'_g\le(1-z)b'_h(4110+96)/1.5\). The decrease in the total charged count also contributes \(-\theta(1-z)b'_h\) to \(P'_g\) and was discarded for this upper bound. The hot mean pressure gain per event exceeds \((2/3)(3420-6.1-400)\) keV, hence \(P'_g\le1.4(1-z)S\). [Daughter kinematics and thermal normalization](shaped-wall-coupled-collisional-burn.md)

Consequently
\[
 g/S\le\nu\,[0.4+2.6z-4z^2]\le10(0.8225),\qquad
 g-H_2\le8.46 S .
\]
The same upper bound covers the rate ramp. Its support volume, including the part with still-hot spectra but changed \(\nu\), is counted as active below.

**Inactive gas.** Each D/e part has zero tritium and \(R'=0\). On the cold D/T interpolation the slow parents have \(K\le1\) keV and all other parents are beyond the incident cut. No old pair reacts, hence \(P_g'=0\). The first accepted contribution needs one refreshed particle with \(K>7\) keV from a matched target of at most 0.2 keV. Its fraction is below \(3.2\times10^{-12}\) as in N-384. A nonuniform D/T split in this stage still obeys \(n_D n_T\le(7.525\times10^{21})^2\) since \(n_D+n_T=1.505\times10^{22}\). The microscopic rate bound, both parents and the conditional daughter energy give \(R'\le0.3\nu\) (in SI). This product estimate explicitly covers mixtures with more D than T. For the preceding D/e stage the same inequality holds with no temperature assumption. First-rate matching, the energy bound \(P_g\le2p_*\) and \(S>169008\) give \(\nu>0.35\) on all inactive cells. It follows that
\[
 g-H_2\le-\nu(S-0.3)+0.23 S\le-0.119 S .
\]
[Cold-tail bound](shaped-wall-fuel-buffer-curvature.md) · [Staged distributions and rate tuning](shaped-wall-staged-pressure-production.md)

## A small-volume exchange on the actual shaped vessel

Use the N-285 smooth nested cut parameter and its strictly increasing volume to specify the cuts by volume fraction. Ordinary 15 keV hot gas fills the innermost 50%. The shaped cuts converge to circular reference sections on weak members, so this region contains the original protected core through minor label \(0.66\). Use the next 0.1% to ramp the rate smoothly, the next 0.2% for the hot D/T exchange, and split the outer 49.7% between the tritium-free D/e interpolation and the cold D/T interpolation to the material. Each segment can use a monotone smooth function strictly increasing on its interior and flat to every order at both end cuts. The material's angular normal field is needed only in the outer signed-distance chart. Perform the interpolation from the radially averaged reservoir to the material angular law there, after a radial-only cold D/T interpolation if the chart is narrower. All these outer states have inactive incident supports and the N-383 pressure and target-energy margins throughout. This construction can omit the open homogeneous D/e plateau and reaches the terminal wall law at the material. Dilating all lengths preserves the volume fractions. [Volume cuts](shaped-wall-protected-pulse-performance.md) · [Material angular preparation](shaped-wall-weak-angular-pulse.md)

For these fractions (2) yields
\[
 H_2-\bar g\ge(0.119\cdot0.497-8.46\cdot0.003)S>5600\ {\rm Pa/s^2}.
\]
Thus the core-minus-mean pressure exceeds its allowed magnetic-stress increment by more than \(2800\,t^2\) Pa at every sufficiently small positive regular time. The same conclusion holds for arbitrary subdivisions or oscillations of the inactive gas that retain the given spectral stage and trace bounds and the volume budget. It needs no positive lower bound on its inradius. The physical assumptions concern the common pressure over the whole gas, not merely its end-of-pulse volume average. With a permeable or driven wall the signed pressure flux or Maxwell boundary work would appear in the identities. A time-dependent relaxation frequency, materially different spectra, or a nontangential field can change the source comparison. Neither the constants nor the cap on the active volume are universal stellarator criteria.

The Lean module checks the zero-mean Neumann forcing, vanishing traction and second-order magnetic limit, density-ratio bound, target-energy comparison, local surpluses and deficits, integration over arbitrary measurable sets and the physical interval exclusion. The elliptic PDE, initial source differentiation and whole-vessel Maxwell and kinetic reductions are manuscript arguments. [Lean certificate](../../PlasmaLean/Design/GlobalIgnitionBalance.lean)
