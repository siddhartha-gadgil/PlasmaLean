# Ignition tests for arbitrary angular distributions on a fixed volume

| Field | Value |
|---|---|
| ID | N-348 |
| Kind | Profile-independent kinetic obstruction, boundary flux counterexample and finite-pulse compensation bounds |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-243 charged-energy accounting, N-256 accepted D–T channel, N-258 product kinematics, N-280 launch virial, N-333 reacting kinetic construction and N-346 thermal depletion virial |
| Dependency requirement | A fixed regular observation volume, a kinetic history justifying the indicated moment, field and boundary identities, and a declared choice of species whose laboratory trace supplies the scalar pressure |
| Produces | A necessary ignition condition for any initial velocity anisotropy or spatial profile, exact work/heat compensation inequalities at each pulse prefix, and a version allowing ordinary energy-conserving collisions |
| Status | The continuum moment equation and divergence theorem are manuscript derivations. Lean verifies the physical trace multiplier, flux counterexample, ignition sign, prefix and Poynting identities, and numerical thresholds. |
| Last updated | 11 December 2026 |

**A prepared interior flux of kinetic stress cannot by itself offset an integrated pressure change at ignition.** For the selected D–T channel, any positive event rate in a fixed volume gives a strictly negative fuel trace source or, if all charged products are included, a strictly positive charged trace source. This holds for arbitrary spatial profiles and angular distributions at any fixed size. A right differentiable history, a passive launch with zero electric field and unchanged boundary traction, and zero boundary flux of the **trace** give an immediate obstruction to successive static scalar equilibria. Electric work, collisions, pressure readout and the boundary conditions each enter explicitly below. [Thermal-only depletion and shaped-wall gate](shaped-wall-reacting-trace-arc.md) · [Original ignition tangent](shaped-wall-ignition-force-balance.md)

## What flows through the boundary

Fix a bounded volume \(\Omega\) with regular boundary and outward normal \(n\), possibly enclosing a multiply connected region. Work in the wall's laboratory frame with kinetic momentum \(\boldsymbol p\), mass \(m_s>0\), charge \(q_s\), rest energy \(M_s=m_sc^2\), total energy \(E_s=\sqrt{M_s^2+c^2|\boldsymbol p|^2}\), \(K_s=E_s-M_s\), \(\gamma_s=E_s/M_s\) and \(v_s=\nabla_pK_s\). The kinetic history obeys the relativistic Vlasov equation with force \(q_s(\boldsymbol E+v_s\times B)\) and local source \(C_s\). Moment integration requires adequate decay in momentum and traces on the space boundary. The kinetic stress is the physical momentum flux \(\int p_i v_j f_s\,dp\). An anisotropic distribution, a local drift, and an equilibrium carrying ordinary plasma current are all admissible. A pressure defined in a moving fluid frame requires an additional bulk correction. [Relativistic moment definitions](https://arxiv.org/abs/1303.2899) · [Rein's Maxwell–Vlasov conservation identities, §2](https://archive.intlpress.com/site/pub/files/_fulltext/journals/cms/2004/0002/0002/CMS-2004-0002-0002-a001.pdf#page=3)

Select the populations actually defining \(p_{\rm tr}\), for example D/T/e or D/T/e plus fast alphas. Put
\[
\chi_s=\boldsymbol p\cdot v_s
=K_s\left(1+\frac{M_s}{M_s+K_s}\right)
=2K_s-\frac{K_s^2}{M_s+K_s},\qquad
\nabla_p\chi_s=(1+\gamma_s^{-2})v_s .
\]
Write \(S=\int_\Omega 3p_{\rm tr}\), \(J_\chi=\sum_{\rm sel}q_s\int(1+\gamma_s^{-2})v_s f_s\,dp\). Multiply the kinetic equation by \(\chi_s\), integrate over phase space and sum over the selection:
\[
\dot S=-F_\chi+\int_\Omega \boldsymbol E\cdot J_\chi
  + \int_\Omega\sum_{\rm sel}\int\chi_s C_s\,dp,\qquad
F_\chi=\int_{\partial\Omega}\sum_{\rm sel}\int \chi_s(v_s\cdot n)f_s\,dp\,dA .
\]
The magnetic force is orthogonal to \(\nabla_p\chi_s\) particle by particle, and its momentum divergence vanishes. All spatial gradients of the kinetic third moment have become the single boundary term \(F_\chi\). The plasma may have a nonzero interior third moment and a strongly varying stress tensor.

Elastic specular reflection makes \(F_\chi=0\), as does an occupied isotropic stationary collar at the chosen cut. More generally \(F_\chi\) can be measured. At zero ordinary signed kinetic-energy flux \(\int_{\partial\Omega}\sum K_s(v_s\cdot n)f_s=0\), the outward and inward one-way energy fluxes agree at a value \(Q\). Since \(K_s\le\chi_s\le2K_s\), their two one-way trace fluxes belong to \([Q,2Q]\). Thus \(|F_\chi|\le Q\), also in the time-integrated version with equality of the two cumulative energy fluxes. This bound applies to the selected populations and the same surface. A wall heat limit on another surface supplies no bound on an internal cut.

For an explicit counterexample to equality of the two signed fluxes, consider two equally numerous outward unit particle fluxes with energies \(a-d,a+d\), and twice that unit flux inward at energy \(a\), where \(0<d<a\). The total signed particle flux and energy flux both vanish. For one positive rest energy \(M\), the signed outward trace flux per unit number flux is
\[
\chi(a-d)+\chi(a+d)-2\chi(a)
=-\frac{2M^2d^2}{(M+a)(M+a-d)(M+a+d)}<0.
\]
The example can use smooth positive-energy beam spectra. Integrate the same construction in \(a\) against a smooth compactly supported probability density with support above \(d\). Normalizing each incoming or outgoing angular distribution by its normal particle flux preserves the identities, with angles supported away from grazing. It describes a permeable or energy-selective boundary; exact specular reflection pairs the ingoing and outgoing flux at the same energy. [Compiled multiplier, bounds and counterexample](../../PlasmaLean/Design/KineticTraceIgnition.lean)

## At the instant of ignition

For any fixed \(x_0\), define the magnetic energy \(G=\int_\Omega |B|^2/(2\mu_0)\), the static scalar stress \(T=(p_{\rm tr}+|B|^2/(2\mu_0))I-B\otimes B/\mu_0\), and its actual boundary dilation moment
\[
 W=\int_{\partial\Omega}(x-x_0)\cdot Tn,\qquad {\cal V}=S+G-W .
\]
If \(\nabla\cdot T=0\), testing with \(x-x_0\) gives \({\cal V}=0\). The cut need not be a flux surface and \(\Omega\) need not have a magnetic axis or toroidal symmetry. Surface terms of a real interior sheet must be included if that sheet has independent forces. The statement applies whenever a static bulk-plus-interface stress has the asserted divergence and traces.

At a regular instant with \(\boldsymbol E_0=0\) throughout the volume, Faraday's law gives \(\dot B_0=0\) there for any initial \(B\). If \(\boldsymbol E_0\) is electrostatic, the volume is neutral, and the potential takes the same constant value on its whole boundary, the harmonic Dirichlet problem itself gives \(\boldsymbol E_0=0\). A measured stationary collar gives \(\dot W_0=0\); more generally use the measured traction derivative. A conductor alone fixes only part of the magnetic boundary data. Assume the initial snapshot is scalar-balanced, and impose zero trace flux, no other trace-producing collision or applied source at launch, and \(\dot W_0=0\).

Let \(\dot Y_0>0\) be the **actual total rate** of accepted D–T events in \(\Omega\). No Maxwellian hypothesis is required for the following estimates once this rate exists. Each accepted pair has CM kinetic energy above 8 keV, initial parent kinetic energies below 200 keV each, and positive ion rest energies above \(1.8\times10^6\) keV. Kinetic energies in the lab sum to at least those in the CM frame. The two removed traces total more than \(15.9984\) keV. For the charged-product convention every outgoing alpha has laboratory momentum magnitude greater than 103.6 MeV/\(c\) and total energy below 3750 MeV, while the two parent traces total at most 800 keV. Thus the outgoing charged trace minus the two removed traces exceeds \(2062\) keV per event for every accepted direction. [Selected binary energy range](shaped-wall-collisional-thermal-burn.md) · [Boost and product bounds](shaped-wall-coupled-collisional-burn.md)

The necessary equilibrium virial derivative is therefore strictly negative on D/T/e and strictly positive on D/T/e plus all charged ash, in the respective conventions. With right differentiability, a nonzero derivative at a zero excludes any sequence of further zeros approaching launch from positive time. This conclusion at a **fixed size** needs no time for a signal to cross the device. In contrast, compensating work or boundary exchange supplied directly at launch enters with its actual sign. Reclassifying an existing alpha as thermal changes the thermal-only source and must be accounted for. Arbitrary angular preparation can also change the reaction rate itself, so the positive-rate hypothesis is substantive.

## What must be supplied throughout a finite pulse

Integrate the moment equation on any prefix \([0,t]\). Use \(Y\) for the counted events, \(Q_\chi\) for their total selected trace change, \(H_\chi\) for all other volume trace sources, \(A_\chi=\int_0^t\int_\Omega\boldsymbol E\cdot J_\chi\), \(L_\chi=\int_0^t F_\chi\), and \(\Delta\) for endpoint change. Every term has units of joules:
\[
\Delta{\cal V}=Q_\chi+C,\qquad
C=H_\chi+A_\chi-L_\chi+\Delta G-\Delta W .
\]
Starting and ending with scalar equilibrium requires \(C\ge(15.9984\ {\rm keV})Y\) for D/T/e, or \(-C\ge(2062\ {\rm keV})Y\) when the fast alphas are included. If bound strictly on the other side, the endpoint is excluded. If the bounds hold at every prefix with positive \(Y\), this excludes static balance throughout that part of the pulse without any assumption of spatially homogeneous particle trajectories. A stationary collar alone sets \(\Delta W=0\) and the corresponding boundary flux; it does not set the interior electric work to zero.

There are two alternatives for pricing that work.

* **Measured cubic velocity moment.** Let \(j_s=q_s\int v_s f_s\), \(R=\sum_{\rm sel}q_s\int(|v_s|^2/c^2)v_s f_s\). Because \(J_\chi=2j_{\rm sel}-R\), Poynting's identity for the actual Maxwell fields gives
  \[
  A_\chi+\Delta G
   =-\int_0^t\!\!\int_\Omega\boldsymbol E\cdot R
    -2A_{\rm omitted}-2L_{\rm Poynting}-2\Delta U_E-\Delta G .
  \]
  Here \(A_{\rm omitted}\) is ordinary electric work on all currents omitted from the selected species, including any externally imposed volume current, \(L_{\rm Poynting}\) is signed outward field-energy transfer, and \(U_E=\int_\Omega\epsilon_0|\boldsymbol E|^2/2\). The identity uses the total Maxwell current. For an initial harmonic \(H\) and a protecting collar with zero tangential electric field throughout, Faraday integration by parts gives \(\int H\cdot(B-H)=0\). Hence \(\Delta G=\int |B-H|^2/(2\mu_0)\ge0\). If \(\boldsymbol E_0=0\) also \(\Delta U_E\ge0\). Both storage terms in this expression then reduce the credit available to oppose fuel pressure loss. These signs do not follow for an arbitrary current-carrying initial guide.
* **Only ordinary kinetic-energy conservation in collisions.** Let \(U_K=\int_\Omega\sum_{\rm sel}\int K_s f_s\) and \(D_{\rm rel}=\int_\Omega\sum_{\rm sel}\int K_s^2/(M_s+K_s) f_s\). Then \(S=2U_K-D_{\rm rel}\) exactly. Write \(Q_K\) for signed kinetic energy from primary reactions in the selection, \(H_K\) for other local ordinary kinetic-energy gains and \(L_K\) for signed outward ordinary kinetic-energy flux, all integrated on the prefix. Combining the ordinary kinetic and Poynting energy identities gives
  \[
  \Delta{\cal V}
   =2Q_K-\Delta D_{\rm rel}+2H_K-2L_K-2A_{\rm omitted}
        -2L_{\rm Poynting}-2\Delta U_E-\Delta G-\Delta W .
  \]
  Any elastic collision operator preserving the sum of ordinary kinetic energies of the selected populations gives zero contribution to \(H_K\), even if it changes \(S\). Elastic exchange with an omitted species still counts. Under fixed boundary traction, zero signed ordinary flux and other energy transfers, and the two nonnegative storage conditions, a thermal-only static endpoint necessarily has
  \[
     (16\ {\rm keV})Y \le D_{\rm rel}(0)-D_{\rm rel}(t)\le D_{\rm rel}(0).
  \]
  This bound even allows nonzero ordinary energy carried in both directions through the boundary. A measured electron spectrum matters: an upper bound on starting thermal energy alone need not put the relativistic electron defect below this threshold. The defect formulation also permits independently measured signed omitted-current work and field/particle power flows. [Charged-energy budgets allowing redistribution](shaped-wall-ash-exhaust.md) · [Magnetic pairing on a protected cut](shaped-wall-shielded-pulse-equilibrium.md)

## Physical power and area requirements

Use \(1\ {\rm keV}=1.602176634\times10^{-16}\) J. At the N-333 reference lower reaction rate \(0.0080(5\times10^{19})\ {\rm m^{-3}s^{-1}}\) per protected hot volume, the two trace compensation magnitudes exceed **1,025 W/m³** for fuel alone and **132,100 W/m³** with charged products. At a measured cumulative count \(0.0121(5\times10^{19})\ {\rm m^{-3}}\), they exceed **1,550 J/m³** and **199,800 J/m³** respectively. These numbers are for the trace in the virial; the corresponding scalar pressure change is one third of the trace per volume. If the definite rate or count is known only on a hot subvolume, multiply by that subvolume. Other accepted events have the same sign and can only strengthen the bound.

For example, at zero net ordinary heat flux across the **same enclosing material surface** and with all other compensating channels zero, a 600 W/m² one-way material limit can offset at most \(600|\partial\Omega|\) W via trace flux. At the stated rate this alone cannot support the fuel-only test if \(V_{\rm hot}/|\partial\Omega|\ge0.586\) m, or the charged-product test if the ratio is at least \(0.00455\) m. A truly specular wall has zero trace flux at every area. In the actual N-333/N-346 construction an interior observation surface has a stationary protecting collar, and stronger signed, spatially resolved estimates already exclude the candidate. The general result explains exactly what a proposed change of preparation, thermalization, current drive or material exchange must pay on its own control volume. It supplies neither a universal stellarator exclusion nor a claim of uninterrupted electric power production. [Actual shaped-wall pulse](shaped-wall-evolving-thermal-pedestal.md) · [Compiled prefix and ignition tests](../../PlasmaLean/Design/KineticTraceIgnition.lean)
