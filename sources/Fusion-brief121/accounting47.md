# Independent audit of the operating meters

The user's 21 December 2026 brief §§01, 08, 10, 20 and 22 controls. I checked [B04, opening tests](sources/papers/B04.md), [C02, pp. 13–14](sources/papers/C02.md), [B05, pp. 1 and 12–14](sources/papers/B05.md) and the experimental papers below. The fixed operating specification determines admissibility. This audit gives tests of its implementation. It introduces no additional power cap, pressure limit or alternate scoring route.

## 1. Physical evidence and what cannot be inferred

* **D–T operation.** [Maggi et al., Nuclear Fusion 64, 112012 (2024)](https://doi.org/10.1088/1741-4326/ad3e16), [open copy](https://biblio.ugent.be/publication/01J7FWGF0WSZSV69S3XF114H29/file/01J9P994JWEYPMYV823QSQ7V90.pdf), pp. 7–9, 15 and Figs. 6–8, describe JET DTE2. The active gas plant stored, supplied, recovered and recycled tritium. Its torus and cryopanel inventory had an 11 g daily limit and the plant could process 90 bar L of all hydrogen isotopes daily. Restrictions included panel regeneration, accountancy, neutron fluence and access. The paired fission chamber and activation foil measurements agreed within a target uncertainty below 10% for the reported comparison. That result gives no bound on the instantaneous error of a new installation. Neither the legal limits nor the hardware capacity transfer to another machine. Pulse 99971 achieved 59 MJ. Beam-driven reactions mattered.
* **Gain convention.** [Wurzel & Hsu, Physics of Plasmas 32 (2025)](https://doi.org/10.1063/5.0297357), [v6 tables and Fig. 4 caption](https://arxiv.org/pdf/2505.03834v6), use heating crossing the vacuum vessel for magnetic devices. Their JET 99971 and 104522 ratios use 5 s and 3 s averages respectively. The 69 MJ total for 104522 and the reported ratio near .37 describe different quantities. Our Q also charges energetic fuel and other plasma supplies and requires a strict margin throughout 20 s. Time-integrated neutron yield alone cannot supply that margin.
* **Triple product.** [1996 IAEA proceedings vol. 1, printed p. 39](https://www.qst.go.jp/uploaded/attachment/10155.pdf#page=55), Ushigusa et al., Table I, give JT-60U E26939 values 4.35, 45 and .75 in \(10^{19}\ {\rm m^{-3}}\), keV and s. [Ishida et al., same proceedings, printed p. 319](https://www.qst.go.jp/uploaded/attachment/10155.pdf#page=335), Table I, give 4.6, 45 and .75. Their products are 1.468125 and 1.5525 in \(10^{21}\ {\rm keV\,s\,m^{-3}}\). The first table prints 1.53 in the triple column. No increase or decrease to the project's floor follows from multiplying these rounded and differently reconstructed values. Wurzel & Hsu's v6 E26939 entry (.26 s and \(5.1\,10^{20}\)) is marked for a transient conversion. See [their earlier §IV A 6, equations 47–53](https://arxiv.org/pdf/2105.10954). \(W/P_{\rm heat}\) and \(W/(P_{\rm heat}-\dot W)\) differ. E31872 is another shot.
* **Duration.** [Litaudon et al., Annex 2](https://www.osti.gov/servlets/purl/2281797), p. 39 of the manuscript, define phase-averaged quantities and maximum injected power including ohmic input without subtracting beam shine-through. The [CICLOP update, §§3 and 4.4](https://doi.org/10.1088/1741-4326/ae89cc) describes JET D–T energy, phase length and triple product separately. A phase average cannot establish an upper bound on a short peak. [Bannmann et al., Physical Review E 114, 015201 (2026)](https://doi.org/10.1103/q59k-8m26), [Table I and p. 3](https://harvest.aps.org/v2/journals/articles/10.1103/q59k-8m26/fulltext), use diamagnetic energy, absorbed electron cyclotron power, neutral-beam power reaching plasma, and central ion density inferred using effective charge and carbon dominance. Their peak and 1.9 s mean are distinct. None is the whole charged inventory and .50 m³ thermal sample without an additional calibration.

Before an R success, audit comparable short peaks across machines. For each cite the shot, instant, support volume, fuel species, impurity and fast corrections, kinetic inventory, simultaneity, source convention, derivative, calibration, publication corrections and uncertainty. Do not discard inconvenient reports solely because a conversion is hard. If potentially higher values remain unresolved, the threshold review remains open. \(L_{\min}=3.06\,10^{21}\) in keV s m\(^{-3}\) is valid for rejection tests. I did not establish an exhaustive current maximum.

## 2. Charge, current and the two different power meters

The signs below use outward normals. At every complete oriented meridional section integrate *plasma conduction current* including all charged tails, currents parallel to the magnetic field and returning plasma. Use the absolute value of the signed integral. Independently retain enclosed cuts, integral of the absolute normal component, peak density, wall currents and field displacement current. An Ampère loop measures a combination, so subtract other contributions before comparison. For a fixed sector between two such meridians at \(\phi<\psi\), continuity gives
\[
 I_\psi-I_\phi=-\dot Q_{\rm sector}-I_{\rm remaining\ faces}.
\]
Include all ports, exposed walls and source charge consistently. A measurement at one section need not bound the others.

**Q.** Take the physical macroscopic D–T event rate and multiply by the mass defect of the reaction in joules. The outgoing alpha and neutron share the incoming kinetic energy as well as the release. Crediting the entire outgoing kinetic sum would also credit the incident fuel. In kinetic calculations use the incident pair distribution with relative flux and measured nuclear law. Independence, isotropy and a temperature-only reactivity need a controlled error if substituted. Experimentally convert the calibrated neutron signal to a D–T rate with source geometry, anisotropy, flight and instrument time response, backgrounds, other reactions and secondary production removed.

At the declared launch surfaces count all externally supplied plasma power gross, including energetic incoming fuel. For beam fuel do not add particle kinetic power to a launch meter that already includes it. Separate the absorbed fraction and count work and reacceleration on returned material only for the new external contribution. A new external launch is charged at launch even if later reflected. An internal conversion between already counted channels is neutral. For independently driven slow electromagnetic or mechanical channels trace the actual positive transfer to plasma, including energy released from a previously external store. Resolve hardware storage, power returned to supplies and losses before identifying this transfer. A falling device store, a zero command or a net negative utility meter cannot certify zero input. Keep the preparation, replacement, hot plasma draw, shutdown and facility electricity accounts separately. With 7 MW total nuclear power and 8 MW launch at 75% absorption, Q fails by 1 MW even though nuclear power exceeds absorption by 1 MW.

**R.** In the main vessel inventory let \(F_{\rm in},F_{\rm out}\ge0\) be the incoming and outgoing charged kinetic powers at its boundary, integrated separately with the appropriate relative normal streaming speeds. Put \(J_E=\mathbb E\int j_{\rm plasma}\cdot E\,dV\), summing all charged species and integrating through the volume before splitting the sign. The expectation is the specified macroscopic phase ensemble at the same slow time. Take the product inside the expectation. In each elementary event \(r\), \(\Delta K_r\) is total post-event charged kinetic energy less total pre-event charged kinetic energy, in joules. Use the full event-rate measure \(d\Gamma_r\) per second and integrate over the vessel, incident states and outcomes at this instant, including phase. With \(a_\pm=\max(\pm a,0)\),
\[
 \begin{aligned}
 P_{\rm src}&=F_{\rm in}+(J_E)_++\sum_r\int(\Delta K_r)_+\,d\Gamma_r,\\
 P_{\rm loss}&=F_{\rm out}+(J_E)_-+\sum_r\int(\Delta K_r)_-\,d\Gamma_r .
 \end{aligned}
\]
Here every non-Lorentz transfer to or from charged kinetic energy is represented by the specified events. If the fixed equations also include continuous non-Lorentz forces, include their kinetic work on both lines with the prescribed sign split. For example, for a separate continuous force channel with signed work \(U\), append \(U_+\) and \(U_-\) respectively after the prescribed ensemble expectation. An error estimate for a neglected force must propagate through both signs. These equations follow by multiplying the physical kinetic equation by lab kinetic energy and integrating, with \(dW/dt=P_{\rm src}-P_{\rm loss}\). Require the full source and sink separately finite. Enforce both this identity and an independent enclosure of the terms.

* Resolved heating enters through the actual work. Adding a gyrotron command, a launched-power measurement or a second deposition term for that same work double counts. If the two species each exchange 5 MW with the field in opposite directions, their net work vanishes. The same applies to two locations with compensating work. Report these internal transfers in the stability and load audit. The sign split is for the prescribed inventory only.
* Charged-particle elastic collisions transfer energy internally. Count neither particle's separate gain as a source. A D–T event changes the charged energy by \(K_\alpha-K_D-K_T\) for the two-body channel. Count each actual charged secondary and actual later change when it occurs. Alpha slowing into other charged particles is internal. Charge exchange, ionization, recombination, escaping or reabsorbed light and interactions with neutrals need their own event stoichiometry. Resolve each event once.
* The elementary event list and the partition between resolved electromagnetic modes and explicit radiation matter. Reclassifying a wave or regrouping independent reactions before taking signs can change the loss for exactly the same \(W\). A model that delivers only the signed change does not determine this score. For example two independent event classes adding 3 MW and emitting 2 MW give the same net change as one adding 1 MW, yet the first has a 2 MW debit and the second none. Require \(\sum_r\int|\Delta K_r|\,d\Gamma_r<\infty\). A singular approximation with only signed convergence needs a separate error bound on positive and negative parts.
* A fast oscillation \(j=j_0\cos\theta,\ E=E_0\cos\theta\) at uniform phase has work \(j_0\cdot E_0/2\) even if the averaged current and field vanish. The sign of the expectation is prescribed here. Rectifying the individual oscillations changes the accounting. No time-window averaging of the performance margins is permitted.

## 3. A rigorous debit for ambiguous low-energy nonthermal ions

Keep \(V_c=.50\,{\rm m^3}\) fixed physically about the reference axis, selected before shot and before uncertainty realization. Average the *local* thermal main-ion product. For each main species first cap the **laboratory** kinetic energy of the population eligible for this sample at 120 keV. Exclude directed and nonthermal ions even below that cut. Use primary tags, validated relaxation and independent spectral and velocity evidence with uncertainties. Unresolved decomposition is a set of admissible thermal subdistributions, with the same calibration and dynamical constraints through the pulse. A lower certification uses the infimum over all such decompositions. A favorable fit with no error allowance cannot decide it. None of these cuts removes any charged energy from global \(W\).

Here is a computable fallback bound when the spectroscopy limits only the number of contaminants. At one position, time, phase and for one main species let \(f=t+q\) be the retained distribution, with thermal part \(t\) and unknown nonthermal part \(q\), both nonnegative. Write \(M=mc^2\) and \(E_p=M+K\) in keV. The measure \(d\nu\) includes the local particle number density in the lab. With dimensionless boost \(\beta\), \(\gamma_\beta=(1-|\beta|^2)^{-1/2}\) and \(E'=\gamma_\beta E_p(1-\beta\cdot v/c)\), define
\[
 p_\beta(\nu)=\frac13\int\frac{E'^2-M^2}{E_p}\,d\nu,\qquad
 p_L(\nu)=\inf_{|\beta|<1}p_\beta(\nu).
\]
The units are keV m\(^{-3}\). This is the stress trace divided by three in the boosted frame, by invariance of \(d^3p/E_p\). Zero density contributes zero. For nonzero retained density the minimum is attained since speeds are bounded away from \(c\). The trace differs from the energy density in the same frame by a boost-invariant scalar. A first variation in the minimizing frame therefore gives vanishing energy flux, the Landau frame. Remove bulk flow independently per species. The infimum is concave in the measure, so pooling velocities from different points or coherent oscillation phases before removing flow can overestimate the pressure. Two opposite cold streams from distinct positions illustrate the error.

Put \(g=1+120/M\) and \(n_q=\int dq\). Then
\[
 \max\left(0,p_L(f)-\frac43Mg(g^2-1)n_q\right)
 \le p_L(t)\le p_L(f).
\]
Indeed a minimizing velocity for \(t\ne0\) has speed at most \(c\sqrt{1-g^{-2}}\). A faster boost would send every parallel momentum to strictly negative values along the boost direction, contradicting zero energy flux. Use the zero boost if \(t=0\). At this boost
\[
 \frac{E'^2-M^2}{E_p}
 =E_p\gamma_\beta^2(1-\beta\cdot v/c)^2-\frac{M^2}{E_p}
 \le M g^3(2-g^{-2})^2-M/g=4Mg(g^2-1).
\]
Test \(p_L(f)\) at that same boost and use linearity before minimization. Monotonicity gives the other direction. The coefficient is below **320.062 keV per ambiguous ion** for \(M\ge938000\) keV. This loose worst case needs no Maxwellian fit. Merely subtracting the contaminant's laboratory pressure could miss the change of frame. For an exact test, let \(t\) and \(q\) be two cold beams of equal density \(n\) and opposite velocities with common \(\gamma\in(1,g)\). They have \(p_L(t)=0\), yet \(p_L(f)-p_{\rm lab}(q)=nM(\gamma-1/\gamma)/3>0\). This limiting example isolates the frame mistake. A diagnostic that supplies no useful upper on \(n_q\) may leave a zero lower bound.

With \(j_{\rm keV}=1.602176634\,10^{-16}\) J/keV, \(3j_{\rm keV}V_c b_c\le2W\) because \(p_L\le p_{\rm lab}\) and \((E_p^2-M^2)/E_p\le2K\). Thus with \(W\) in MJ and \(P_{\rm loss}\) in MW, at the provisional floor and a fortiori at a higher threshold, every qualifying R instant satisfies
\[
 0<P_{\rm loss}\le\frac{W^2}{0.735399075006\,V_c}.
\]
The constant has units MJ s m\(^{-3}\). This inequality is necessary only. It checks units and severe violations without presupposing the electron temperature or quasi-neutrality.

## 4. Audit the inequalities in continuous time

Let \(a=b_c/L\), \(A(s,t)=\int_s^t a\). Assume positive absolutely continuous \(W\), piecewise continuous powers with finitely many jumps, continuous one-sided extensions and all applicable values checked on both sides. For R, \(0<P_{\rm loss}\le aW\) implies for every \(s<t\)
\[
 e^{-A(s,t)}W(s)+\int_s^t e^{-A(r,t)}P_{\rm src}(r)\,dr
 \le W(t)\le W(s)+\int_s^t(P_{\rm src}(r)-\epsilon)\,dr
\]
for any common positive lower bound \(\epsilon\) on loss. Such a bound exists on a compact finite partition with the stated strictly positive one-sided values. Conversely, knowing both inequalities for every subinterval with a common \(\epsilon>0\) yields the pointwise test by one-sided differentiation. Without that uniform margin, just a strict upper on every nondegenerate interval misses an isolated zero of the loss, for example \((t-1)^2\) in scaled units. For Q the analogous characterization is \(\int_s^t(P_{\rm fus}-P_{\rm in})\ge\epsilon_Q(t-s)\) for every subinterval with one \(\epsilon_Q>0\). A positive total is weaker. A jump of energy requires its actual budget. Resolve any impulsive idealization into its bounded physical delivery law before asserting the pointwise power tests.

Even exact discrete endpoint data can conceal a narrow excursion. For an independent estimate, suppose each of two stored-energy measurements at \(t\pm h\) has error at most \(\sigma_W\) and \(|W''|\le B\) across that interval in MJ s\(^{-2}\). The central slope has error at most \(\sigma_W/h+Bh/2\) MW by the triangle inequality and integration of the slope deviation. With \(\sigma_W=.010\) MJ and \(B=50\) MW/s, even the optimal half-width \(h=.020\) s gives a 1 MW worst-case allowance. These are illustrative error inputs. Instrument response, clock offsets, sampling gaps, one-sided estimates at commands, unresolved tails and \(P_{\rm src}\) errors all remain. Report both the strict lower on \(P_{\rm loss}\) and the lower margin of \(b_cW-LP_{\rm loss}\) on the same trajectory.

## 5. Exact numerical checks

Run this snippet with Python 3. The exact fractions check arithmetic and the stated nominal input values. They certify no experimental uncertainty.

~~~python
from fractions import Fraction as F
M = F(938000)
g = 1 + 120/M
b = F(4,3)*M*g*(g*g - 1)
assert b == 320 + 4*120**2/M + F(4,3)*120**3/M**2 < F('320.062')
assert F('4.35')*45*F('.75')/100 == F('1.468125')
assert F('4.6')*45*F('.75')/100 == F('1.5525')
assert F('1.5')*F('1.602176634e-16')*F('3.06e21')/10**6 == F('.735399075006')
assert F('.010')/F('.020') + 50*F('.020')/2 == 1
~~~
