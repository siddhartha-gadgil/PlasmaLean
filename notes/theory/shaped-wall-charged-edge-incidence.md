# A conducting wall must see one sign of an isotropic hot plasma

| Field | Value |
| --- | --- |
| ID | N-289 |
| Kind | Finite-pulse kinetic obstruction |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-220 for the connected solid torus, N-270 for relativistic one-way flux, N-278 and N-281 for isotropic kinetic transport, N-285 for the operating point |
| Dependency requirement | All charged species remain locally isotropic in the stationary wall frame on a positive time interval, all kinetic sources are even in momentum, the charged gas fills the vessel, its volume charge supplies Gauss's law, and its spectra have continuous gas-side traces at a single connected perfectly conducting boundary. |
| Produces | At each time one sign of charge has wall kinetic energy incidence at least its local half-range core moment. Core electron and deuteron floors of 10 keV and \(4\times10^{19}\) m⁻³ imply total gross wall incidence above 28.6 GW/m² at every wall point. |
| Status | Lean checks the sign test, radial pressure integration on a band, pressure and curl algebra, boundary access from the weak minimum principle, extension of the spectrum to a contact, half-line integral comparison, relativistic power bound and finite-pulse contract implication. The kinetic moment reductions, potential topology, PDE minimum principle and gas trace regularity are detailed below. |
| Last updated | 10 December 2026 |

An electrostatic sheath can retard one charge sign. In a filled, exactly isotropic plasma on this conducting solid torus, the self-consistent field must deliver the other sign to the entire wall with its core spectrum shifted **upwards** in energy. The comparison allows arbitrary net volume charge, finite sheath voltage and compact momentum support. It uses no guiding-centre approximation or field-line transport estimate. [Lean proofs](../../PlasmaLean/Theory/Kinetic/ChargedEdgeIncidence.lean)

## Determine the sign and the electric potential

Fix an interior time in the interval of isotropy. Let \(F_s(x,K)\) be the number phase density with respect to \(d^3p\) for species \(s\), with \(r=|p|\), \(M_s=m_sc^2\), \(K=\sqrt{M_s^2+c^2r^2}-M_s\) and \(v=dK/dr>0\) for \(r>0\). Assume sufficient classical regularity up to the gas side of the wall to take the derivatives and traces below, finite moments, and vanishing radial integration-by-parts endpoint terms at infinity. Smooth compactly supported spectra qualify. Every source evaluated on this solution is even under momentum reversal. Since isotropy persists for an interval, the time derivative is even too. The magnetic force is perpendicular to the radial momentum gradient. The odd kinetic equation reduces to

\[
 \nabla_x F_s=-q_s E\,\partial_K F_s\quad (K>0).
\]

This identity applies to simultaneous snapshots even if the magnetic field was allowed to evolve. Integrating with density and pressure weights gives

\[
 \nabla n_s=q_s a_s E,\qquad
 a_s=4\pi\int_0^\infty (r^2/v)'F_s\,dr\ge0,\qquad
 \nabla p_s=q_s n_s E .
\]

Indeed, \(r^2/v=r(K+M_s)/c^2\) is increasing, and \(p_s=(4\pi/3)\int r^3v F_s\,dr\). Differentiating the latter at fixed momentum gives \(-(4\pi q_s/3)E\int r^3\partial_r F_s\,dr=q_s n_sE\). The endpoint at finite cutoff \(R\) is \(-R^3F_s(R)\) before multiplication by \(4\pi q_s E/3\). These identities also follow from vanishing momentum density and the isotropic pressure tensor in the local momentum equation. An interval matters because a single isotropic snapshot can have a nonzero time derivative of its momentum density. [N-278 kinetic reductions](shaped-wall-isotropic-charge.md)

Write \(\rho=\sum_s q_s n_s\), \(\chi=\sum_s q_s^2a_s\); then \(\nabla\rho=\chi E\). The PEC tangential condition makes the **gas volume-charge trace** constant, \(\rho_w\), on the connected wall. The conductor's surface charge can vary independently. When \(\rho_w\ge0\), test weak Gauss with the zero-trace function \(\min(\rho,0)\); when \(\rho_w\le0\), use \(\max(\rho,0)\). On the set \(A\) of the opposite sign, both tests give

\[
 \epsilon_0\int_A\chi |E|^2\,dx +\int_A \rho^2\,dx=0.
\]

The Sobolev truncation has gradient \({\bf1}_A\nabla\rho\) almost everywhere. The two integrals are nonnegative, so continuity gives the wall sign throughout the gas. A zero wall trace permits both tests and forces \(\rho=0\). The source in Gauss's law must be the same \(\rho\) calculated from the mobile species.

There is a second integrability condition. Put \(P=\sum_s q_s p_s\) and \(N=\sum_s q_s^2 n_s\). Then \(\nabla P=NE\), while \(\nabla N=(\sum_s q_s^3a_s)E\). Taking the curl yields \(N\nabla\times E=0\). Assume \(N>0\) throughout the open vessel. Thus \(E^\flat\) is closed. A solid torus has one generator of first homology, represented by a boundary longitude, and the PEC condition kills its period. Stokes's theorem, using smoothness up to the wall, therefore gives a single-valued \(E=-\nabla\phi\) with \(\phi\) constant on the wall. This derives an electrostatic spatial potential at the selected time from the matter and wall conditions.

## Reach a wall trace for every positive energy

Choose deuterons when \(\rho_w\ge0\) and electrons when \(\rho_w<0\). For this species \(q\rho\ge0\), so \(U=q\phi\) obeys \(\Delta U=-q\rho/\epsilon_0\le0\). Its minimum is the common wall value \(U_w\). Given any interior core point \(x\) and \(K>0\), take the component \(C\) of \(\{U<U(x)+K/2\}\) in the gas that contains \(x\). Its closure meets the wall. Otherwise \(C\) is relatively compact in the interior, and continuity and local path connectedness put its entire frontier at \(U(x)+K/2\). The weak minimum principle contradicts its lower interior value. One direct proof perturbs \(U\) by \(-\delta|z|^2\) for sufficiently small \(\delta>0\), preserving the strict boundary gap and giving strictly negative Laplacian at a putative interior minimum. This works for irregular component boundaries too. [Weak minimum principle, Corollary 3.23](https://www.math.kit.edu/iana2/lehre/pdeclassical2023w/media/lew_classicalpde.pdf#page=22)

On \(C\), the function \(G(z)=F_s(z,K+U(x)-U(z))\) is evaluated above \(K/2\) and has zero gradient by the kinetic shell law. It is constant on the connected component and extends continuously to a contact point. On the wall the tangential shell derivative at fixed positive energy vanishes because \(E_{\rm tan}=0\), so the spectrum has the same value on the entire connected wall. Different energies may reach different contact points. Their shift is the **same** \(W=U(x)-U_w\ge0\). Consequently

\[
 F_{s,w}(K+W)=F_s(x,K)\qquad\hbox{for every }K>0 .
\]

The construction compares phase densities at a fixed physical time. It requires neither a dynamical orbit from \(x\) to the wall nor a global single energy ansatz on disconnected trapped regions. The favored species may change over the pulse. [N-281 electric-work identity](shaped-wall-electric-work-spectrum.md)

## Convert the shift into a material incidence test

Integrating the outward direction cosine over a hemisphere gives \(\pi\). Using \(dK=v\,dr\) and \(r^2=K(K+2M)/c^2\), the one-way kinetic energy incidence in SI units is

\[
 Q_w=\frac{\pi}{c^2}\int_0^\infty w_M(K) F_{s,w}(K)\,dK,\qquad
 w_M(K)=K^2(K+2M).
\]

The formula uses energy in joules and phase density per SI momentum volume. Monotonicity of \(w_M\), translation \(K\mapsto K+W\) and the nonnegative wall population below \(W\) give \(Q_w\ge Q_{\rm core}=n_s\langle K|v|\rangle/4\). Additional charged species can only increase total gross incidence.

For both deuterons and electrons take \(M\le1.9\times10^6\) keV, \(T_p=p_s/n_s\ge10\) keV, and \(n_s\ge4\times10^{19}\) m⁻³. A direct threshold bound uses \(p\cdot v\le2K\), so \(\langle K\rangle\ge15\) keV. Relativistic speed at 5 keV exceeds 680,000 m/s for this mass range. Hence \(\langle K|v|\rangle\ge680{,}000(\langle K\rangle-5)\) in keV m/s, giving \(Q_w>10.89\) GW/m².

The certified bound is stronger. In keV units put \(s=p\cdot v\), \(y=K/(c|p|)\), setting \(y=0\) at rest. Then \(K|v|=csy\), and \(s(1-y^4)=4My^2\). The relativistic supporting-line inequality of N-270 at \(z=0.002\) gives

\[
 2(1+z^4)\langle sy\rangle
 \ \ge\ z(3+z^4)\langle s\rangle-4Mz^3,\qquad
 \langle sy\rangle\ge0.05959\ {\rm keV}.
\]

With \(1\ {\rm keV}=1.602176634\times10^{-16}\) J, this gives **\(Q_w>28.6\) GW/m²**, at every wall point throughout the interval. Each favored species needs its own stated core density and pressure floor; they can be sampled at different interior points. A prescribed gross-flux cap of 10 MW/m² fails by a factor greater than 2,860. The same comparison applies to the 600 W/m² gross wall cap of the N-285 operating point under this additional isotropy closure. N-285's actual conditional pulse permits position-dependent angular anisotropy in the transition region. [N-270 shell inequality](shaped-wall-electron-accommodation.md) · [N-285 performance specification](shaped-wall-protected-pulse-performance.md)

Reflection or re-emission can reduce net deposited heat at a given gross flux. A contract measuring net heat alone requires its own accommodation model before this test applies. An open vacuum layer removes the step \(N>0\); fixed background charge alters the weak sign test; disconnected electrodes can impose distinct boundary potentials. Angular anisotropy, odd kinetic sources and a trace with an unresolved sheath also change the hypotheses. The bound applies at the stationary gas-side material surface for the exact closure stated above.
