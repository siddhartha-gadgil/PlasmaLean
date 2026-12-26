# A finite-conductivity pulse bound for the tilted sheet

Fix one N-238 tilted equilibrium and one smooth close liner at positive clearance that has a positive **relaxed** ideal interface gap. In a passive, stationary, magnetoquasistatic thin conducting sheet model, a sufficiently large finite sheet conductance protects a prescribed interface displacement budget for an entire finite pulse. The bound is for every regular unforced solution with the declared initial energy and wall flux reserve. It permits an unstable transparent-wall equilibrium. The isolated ideal gap does not specify the required conductance.

## The static quantity to measure

Let \(\eta\) be the normal interface displacement on \(\Sigma\), \(W\) the liner, \(K\) twice the full potential energy in SI units, and \(g>0\) a lower bound \(K_{\rm ideal}\ge g\|\eta\|_{L^2(\Sigma)}^2\) for the relaxed N-238 problem. Its variation class permits arbitrary solenoidal bulk magnetic perturbations with the kinematic normal traces. A physical fixed-flux variation space can be smaller. On \(W\), write \(y=P A_t\) for the tangential magnetic vector potential projected away from gradients of single-valued scalars. Keep the two harmonic one-form components in this projection and fix the flux-linkage convention at launch. Then \(b_v\cdot n_W=\operatorname{curl}_W y\) distributionally, with the surface orientation convention. For any \(0<a<g\) we need a constant \(C\) such that
\[
                  K+C\|y\|_{L^2(W)}^2\ \ge\ a\|\eta\|_{L^2(\Sigma)}^2. \tag{1}
\]
This bound depends on the magnetic coupling to the particular liner. [Relaxed ideal gap](tilted-stability.md) · [Passive wall rate form and flux ensemble](finite-wall-transfer.md)

**A candidate bound computable on the fixed vacuum gap.** Solve the scalar Laplace equation there with inner normal flux given by \(\operatorname{div}_\Sigma(\eta V)\) in the orientation pointing from the plasma into the gap, zero outer normal flux, and mean-zero potential \(\phi_\eta\). The inner flux has zero integral. Its single-valued gradient \(b_0\) is the minimum-energy ideal vacuum response with periods free. It is therefore admissible in the relaxed ideal lower bound. For any actual solenoidal gap field \(b\) with the same inner normal data, expansion about \(b_0\) and Green's identity give
\[
 \int_{\rm gap}|b|^2=\int_{\rm gap}|b_0|^2+
     2\int_W\phi_\eta\,\operatorname{curl}_W y+\int_{\rm gap}|b-b_0|^2.
\]
Only absolute values will be used for the mixed term. On the closed liner surface integrate by parts to pair \(y\) with the rotated tangential gradient of \(\phi_\eta\). Set
\[
 L=\mu_0^{-1}\big\|\eta\mapsto\nabla_W\phi_\eta\big\|_{L^2(\Sigma)\to L^2(W)}.
\]
It is finite at positive clearance. Indeed the mean-zero Neumann Green kernel and its tangential derivatives are smooth on \(W\times\Sigma\), disjoint smooth boundary components. Integrating \(\operatorname{div}_\Sigma(\eta V)\) by parts gives the cross-surface kernel \(\nabla_{W,y}d_{\Sigma,x}G_N(y,x)[V(x)]\), up to sign. Its Hilbert–Schmidt norm divided by \(\mu_0\) is a sufficient upper bound. Positive magnetic energy exterior to \(W\) can be discarded under the fixed-source passive ensemble. Therefore \(K\ge g\|\eta\|^2-2L\|\eta\|\,\|y\|\), and square completion proves (1) for
\[
                         C=\frac{L^2}{g-a}.
\]
This calculation uses the *relaxed* ideal gap. Using a larger ideal lower bound obtained only under additional magnetic period constraints can invalidate the comparison with the minimizing \(b_0\).

**Independent compactness check.** If (1) failed for all \(C\), choose \(C_k\uparrow\infty\) and normalize \(\|\eta_k\|_{L^2}=1\). The only possibly negative contribution is the bounded surface stress, so magnetic bulk norms stay bounded and \(y_k\to0\) in \(L^2(W)\). On this fixed geometry the two normal traces on \(\Sigma\) bound \(\operatorname{div}_\Sigma(\eta_k H)\) and \(\operatorname{div}_\Sigma(\eta_k V)\) in \(H^{-1/2}\). Noncollinearity controls \(\eta_k\) in \(H^{1/2}\) and gives strong \(L^2\) convergence along a subsequence. At the liner, \(b_k\cdot n_W=\operatorname{curl}_W y_k\to0\) distributionally. Weakly convergent solenoidal gap fields have weakly convergent \(H^{-1/2}\) traces there by the normal trace theorem. These limits coincide, so the limiting field has exactly the ideal liner normal condition. The compression lower bound depends only on \(\int\eta\), and the bounded stress term passes to the limit. Weak lower semicontinuity contradicts \(a<g\) in the relaxed class. Magnetic harmonic components of \(b\) can cost additional nonnegative energy; this proof needs no claim that they vanish when the local normal flux vanishes.

## An initial-value bound, including transients

Use an uninterrupted isotropic sheet of constant conductance \(\Sigma_w=\sigma d>0\). Insulating faces, charge conservation, a stationary conductor and no applied perturbation voltage give \(\boldsymbol K_w=-\Sigma_w\dot y\) for the surface current. Global harmonic circuit components are retained; a time-dependent non-exact electromotive force belongs to an externally driven model. Let \(E(t)\) be physical kinetic plus potential energy, with \(2E\ge K\). In the unforced passive linear evolution \(E'\le-\Sigma_w\|\dot y\|^2\). The sign follows equally from Ohm's law and integrated Poynting flux. This law and the positive sign \(+\gamma\Sigma_w\|y\|^2\) in the real growth-rate pencil refer to the same electromagnetic ensemble. [Thin-sheet and finite-thickness models, Fitzpatrick](https://arxiv.org/abs/2409.11298) · [Field equations used for the bent device](finite-wall-transfer.md)

Define \(F=E+C\|y\|^2\). Equation (1) gives \(2F\ge a\|\eta\|^2+C\|y\|^2\), even when \(E\) is indefinite. By completing a square in \(\dot y\),
\[
 F'\le-\Sigma_w\|\dot y\|^2+2C\langle y,\dot y\rangle
    \le (C^2/\Sigma_w)\|y\|^2\le(2C/\Sigma_w)F .
\]
An integrating factor now gives \(\|\eta(t)\|\le\sqrt{2F(0)/a}\,\exp(Ct/\Sigma_w)\). In particular, let \(2F(0)\le aA_0^2\), \(0<A_0<A_{\max}\), and prescribe duration \(T\). Every prefix respects \(\|\eta(t)\|\le A_{\max}\) if
\[
                 \Sigma_w\ \ge\ \frac{C T}{\log(A_{\max}/A_0)}. \tag{2}
\]
The launch condition includes fluid velocity and stored vacuum and circuit fields. It controls more than the geometric displacement at launch. For an exponential mode with nonzero trace the same estimates imply \(\operatorname{Re}\gamma\le C/\Sigma_w\) in the time-domain model; neither diagonalizing all modes nor excluding transient growth is required for (2). Under standard finite-energy approximation the inequality passes to limits with initial reserves converging and a weak trace available at the specified time. The formal result directly covers differentiable energy/flux paths. Surface \(L^2\) gives an RMS bound after the same area normalization of both amplitudes; a peak displacement or first wall contact requires a stronger norm.

## Why the ideal margin does not set a resistive lifetime

In normalized units let the plasma displacement be \(x\), wall flux \(y\), mass and conductance one, and take \(K=x^2-2bxy+y^2\). Ideal flux freezing \(y=0\) gives gap one at every \(b\). The model has positive magnetic energy \((y-bx)^2\) and a signed interface term \((1-b^2)x^2\). The passive equations \(x''+x-by=0,\ y'+y-bx=0\) dissipate \(|y'|^2\) and give
\[
                       (\gamma^2+1)(\gamma+1)=b^2 .
\]
Choosing \(b=\sqrt{(\gamma^2+1)(\gamma+1)}\) realizes **any** positive growth rate at the same ideal gap, mass and conductance. This is a counterexample within the coupled passive oscillator and wall-flux class. It does not change the already fixed N-238 geometry; it identifies the missing data when interpreting a gap alone.

## Conducting material of finite thickness

There is a second pathwise estimate when through-thickness magnetic diffusion matters. Keep a fixed smooth conducting layer \(D_w\) of positive thickness, with the previously chosen ideal liner as its inner face. Use permeability \(\mu_0\), constant bulk conductivity \(\sigma>0\), insulating faces, no imposed perturbation voltage and magnetoquasistatic Maxwell evolution. Now \(y=P_{D_w}A\) lies in the **volume** space \(L^2(D_w)\); the orthogonal projection removes gradients of single-valued scalar potentials in the material. Ohm's law and charge conservation give volume Joule loss \(\sigma\|\dot y\|^2\). Magnetic energy in the material must be included in \(K\).

For each such fixed layer and \(0<a<g\) there is a finite volume penalty \(C_d\) satisfying (1) with this volume norm. Repeat the compactness argument. If no finite penalty worked, \(y_k\to0\) strongly in \(L^2(D_w)\), hence \(b_k=\operatorname{curl}y_k\to0\) distributionally in the open material. The bounded material magnetic energy makes this weak convergence to zero in all of \(L^2(D_w)\). Divergence vanishes, so the convergence is also weak in \(H(\operatorname{div};D_w)\) and its continuous normal trace tends weakly to zero on the inner face. Magnetic normal flux is continuous through that face. The limiting gap field once again satisfies the ideal condition, contradicting the relaxed gap. This avoids trying to bound the boundary trace of \(A\) by its volume \(L^2\) norm. Harmonic circuit components remain among the controlled wall states.

The same Hilbert-space time proof thus applies with \(C_d/\sigma\) in place of \(C/\Sigma_w\). Their dimensions agree as inverse times. This version permits field penetration in the finite conductor. No equality \(C_d=C/d\), or estimate uniform as \(d\to0\), is assumed. Its static penalty has only an existence proof here. [Finite-layer variational model](finite-wall-transfer.md) · [Fitzpatrick's finite-thickness wall analysis](https://arxiv.org/abs/2409.11298)

The N-238 geometry guarantees existence of finite penalty constants; no numerical \(g,L,C,C_d\), validated available conductance or allowable amplitude reserve for a real device has been supplied. The sheet version requires validity of its thin-wall approximation. Penetrations, contact resistance, prescribed drive fluctuations, plasma rotation, nonlinear evolution and the C5 thermal pulse require their own inputs. The numerical growth rates in earlier close-wall branches used different equilibrium fields and do not transfer. [Earlier resistive-mode example](resistive-wall.md) · [Lean time-domain theorem](../../../PlasmaLean/Theory/Stability/TiltedWallPulse.lean)
