# Can an isotropic plasma sustain a hot core by separating charge?

| Field | Value |
| --- | --- |
| ID | N-278 |
| Kind | Scale-independent multi-species kinetic obstruction on the shaped wall |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-220, N-221, N-230, N-232, N-249, N-265, N-275, N-277 |
| Dependency requirement | A filled connected vessel with one connected stationary perfectly conducting wall. All plasma charge enters Gauss's law. Massive charged species have regular laboratory-isotropic spectra throughout an open time interval and momentum-even local sources. Momentum-tail and boundary traces admit the integrations below. |
| Produces | Spatially uniform spectra from global neutrality, a coercive estimate for an imperfect isotropy law, and identification of the original harmonic field at fixed magnetic flux |
| Status | Lean checks the velocity reversal, radial integration by parts, susceptibility bound, charge identity, almost-everywhere rigidity, continuity upgrade and constancy on an arbitrary connected open region. The reduction of a regular kinetic solution to these local derivatives and weak Gauss data is given below. |
| Last updated | 10 December 2026 |

**On the filled N-220 vessel, a globally neutral plasma that remains locally isotropic in the laboratory frame under momentum-even sources has spatially uniform spectra throughout the interval.** The species can have different, nonthermal spectra, and can react or cool in time. The field, charge separation and material reflection probabilities are initially unrestricted subject to the stated Maxwell and wall conditions. If a positive-density species must stay hot in the core and colder at the inner material trace, this excludes the entire kinetic closure at every scale. The argument starts from each local spectrum and the transport equation, without specifying a global function of particle energy. [Lean source](../../PlasmaLean/Theory/Kinetic/IsotropicChargeRigidity.lean) · [Earlier energy-only exclusion](fixed-field-thermal-profiles.md) · [Finite-pulse core and edge contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

## Opposite directions at the same energy

Fix a smooth massive species of charge \(q_s\). Write \(r=c|p|,\ m_s=m_{{\rm rest},s}c^2,\ e_s=\sqrt{m_s^2+r^2}\) in joules, so \(|v|=cr/e_s\), and \(n_s=(4\pi/c^3)\int_0^\infty r^2 F_s(t,x,r)\,dr\). Suppose the actual phase density is \(F_s(t,x,r)\) on an open time interval. The source on the right of the kinetic equation can be arbitrary subject to equal values at the two opposite momenta. Elastic isotropic relaxation, rotationally invariant reactions on isotropic parent spectra, and isotropic radiation operators are examples when their other inputs share the same symmetry. The magnetic force changes momentum direction, so its contraction with the radial gradient vanishes. Subtract the two equations at \(p\) and \(-p\) for each nonzero radius and every direction. Their time derivatives cancel and
\[
 \nabla_x F_s(t,x,r)=-q_s E(t,x)\frac{e_s}{r}\partial_r F_s(t,x,r).
\]
In particular the antisymmetric derivative is needed even if the sought pulse lasts only a finite time. Momentum isotropy at a single instant does not make its time derivative isotropic. This distinction applies to the cold-edge launch in N-275. [Relativistic bounded-domain kinetic and Maxwell equations](https://arxiv.org/abs/1902.02712) · [Causal kinetic pulse](shaped-wall-causal-burn.md)

Integrate with weight \(r^2\). Assume differentiation under the integral, \(r e_s F_s\to0\) at zero and infinity, and integrability of the displayed moments. With \(C=4\pi/c^3\),
\[
 \nabla n_s=q_s a_s E,\qquad
 a_s=C\int_0^\infty \left(e_s+\frac{r^2}{e_s}\right) F_s\,dr .
\]
The truncated integral up to \(P\) also has the endpoint term \(-C P e_s(P)F_s(P)\). Discarding that term on a measured finite energy band could reverse the conclusion. In the full integral \(a_s\) is strictly positive wherever there is a nonzero population, independent of the signs of its momentum derivatives. For finite mean kinetic energy \(\bar K_s>0\) it satisfies
\[
 a_s \ \ge\ \frac{n_s}{2\bar K_s}.
\]
Indeed \(K_s=e_s-m_s\) gives \(r^2=K_s(e_s+m_s)\), so \(e_s+r^2/e_s\ge r^2/(2K_s)\). For any \(\kappa>0\), multiply by \(2\kappa^2\) and use \((K_s-\kappa)^2\ge0\) to obtain a lower bound \((2\kappa-K_s)r^2\) for the resulting weight. Integrate and set \(\kappa=\bar K_s\). This avoids a reciprocal-energy moment assumption. At the nominal \(n_e=10^{20}\,\mathrm m^{-3}\), \(\bar K_e<23.5\) keV, the electron contribution alone bounds \(\sqrt{\epsilon_0/\sum_s q_s^2a_s}<0.162\) mm. This is a coefficient in the exact identity, with densities and energies taken at the point in question. [Nominal electron energy](shaped-wall-coupled-collisional-burn.md) · [CODATA constants](https://physics.nist.gov/cuu/pdf/all.pdf)

## What the conducting boundary adds

Let \(\rho=\sum_s q_s n_s\), \(\chi=\sum_s q_s^2 a_s\). Then \(\nabla\rho=\chi E\). If \(\rho=0\) on an open part of the plasma containing charged particles, \(E=0\) there and every spectrum has zero spatial derivative there. Global neutrality \(\int_\Omega\rho=0\) is weaker and is sufficient on the actual N-220 geometry.

The zero tangential electric trace makes the limiting gas-side charge density constant on the connected wall, with value \(\rho_w\). This uses a regular density trace and bounded continuous \(\chi,E\) up to the wall. The constant is a **volume charge-density trace**, distinct from the conductor's surface charge. Use the physical Gauss equation \(\epsilon_0\operatorname{div}E=\rho\) with the zero-boundary test function \(\rho-\rho_w\). Integration by parts gives
\[
 \epsilon_0\int_\Omega \chi |E|^2+\int_\Omega\rho^2
    =\rho_w\int_\Omega\rho .
\]
Under global neutrality both integrals vanish. In a filled plasma with \(\chi>0\) almost everywhere, continuity and full support of volume give \(E=0\) throughout the gas. The spatial derivatives of each \(F_s(t,\cdot,r)\) vanish. Connectedness and continuity give the same spectrum at the core and the plasma-side edge, including equality of all defined density, pressure and temperature moments. Finite-pulse maintenance with a strict core/edge temperature contrast therefore fails. If neutrality holds initially, the continuity equation also preserves it for closed charge-conserving local sources and zero total normal particle current. Laboratory isotropy gives zero volume current directly. Applying Faraday and Ampère–Maxwell on the interval now gives \(\partial_tB=0,\ \operatorname{curl}B=0\) where there are no impressed currents. At the original fixed cut flux, with \(\operatorname{div} B=0\) and \(B\cdot n=0\), uniqueness of the harmonic Neumann field recovers the original guide. [Harmonic field and the physical cut flux](../reasoning/2026-12-09-chern-hodge-complex/hodge.md)

In Lean, `neutral_shell_eq` composes the charge identity, the measured electric-field conclusion and the spatial shell equation. The theorem `no_pulse_of_uniform_shells` takes continuous gas-side traces of these shells and the same temperature measurement at both positions. For a declared core floor above the edge ceiling at one time it proves `¬ FinitePulsePerformance s h`. The pulse may have any positive duration and any output goal. [Kinetic theorems](../../PlasmaLean/Theory/Kinetic/IsotropicChargeRigidity.lean) · [Pulse specification](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

A homogeneous, neutral, radiating isotropic pulse with specular reflection gives equality and allows pressure and temperatures to change in time. If electrodes give several boundary components, the boundary terms enter separately. An immobile compensating background in Gauss's law adds its density and gradient. A sheath with a velocity cutoff, a directed source, or an anisotropic transition changes the odd streaming equation. In particular, physical sheath solutions with prescribed incoming half-distributions fall in a different class. An empty gap between the gas and the material also removes the assumption that the gas spectrum has a connected conducting boundary trace. [Homogeneous radiating example](shaped-wall-radiative-pulse.md) · [Kinetic sheath construction](https://www.aimsciences.org/article/doi/10.3934/krm.2020052?viewType=HTML)

## A quantitative test for an anisotropic transition

When an actual or measured moment identity reads \(\nabla\rho=\chi E+R\), \(\chi>0\), use Green's formula without discarding the boundary work \(W=\int_{\partial\Omega}\rho E\cdot n\). In consistent SI units,
\[
 \int_\Omega \chi|E|^2+\frac{2}{\epsilon_0}\int_\Omega \rho^2
 \ \le\ 2W+\int_\Omega |R|^2/\chi .
\]
The pointwise estimate \(-2R\cdot E\le\chi |E|^2+|R|^2/\chi\) gives the bound. The flux \(\int E\cdot n\) vanishes under global neutrality, so one may subtract any constant from the charge trace in \(W\). A cold trace by itself does not bound \(W\) or the moment residual. The error \(R\) must include the odd component of the time derivative, streaming of the actual anisotropic part, and any odd collision or source term after the appropriate momentum integration. Species errors can cancel in charge even while their individual heat transport is large. A bound on the residual of a fitted thermal profile alone does not establish a transport budget.

For the original design this gives a constructive condition. A rigorous hot-core pulse with a cold plasma edge must exhibit directional structure somewhere between them, a space charge supported by an additional source or boundary component, or a failure of another stated hypothesis. Equality of the pressure-tensor eigenvalues alone allows many angular distributions. It is the symmetry of the full momentum distribution under all rotations throughout the pulse that supplies the shell identity. [Quantitative velocity test for a thermal fit](shaped-wall-juttner-temperature.md)
