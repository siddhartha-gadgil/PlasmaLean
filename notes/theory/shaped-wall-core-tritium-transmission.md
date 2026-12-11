# A homogeneous reacting core cannot meet an exactly fuel-free buffer at a transparent cut

| Field | Value |
|---|---|
| ID | N-429 |
| Kind | Velocity-resolved interface obstruction and finite-time tritium inventory estimate |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-256 accepted D–T channel, N-258 homogeneous kinetics, N-275 conservative BGK, N-285 nominal release, N-404 full pressure control, N-407 kinetic jump condition |
| Requires | The actual nominal homogeneous tritium trace of the 15 keV unit-rate protected core. The sharp cut has no surface particle conversion or impulse. The finite-width tests separately specify a stationary interface, field, curvature, and survival on actual flight paths. |
| Produces | A one-way flux of more than \(1.23\times10^{25}\) tritons per m² per second at the hot cut throughout the pulse and a moving-interface total-variation lower bound. A 1.4 mm transition has a measured-survival lower bound on its resident tritium during the gate. |
| Status | The physical Duhamel, coordinate and flow identifications are manuscript arguments. Lean verifies the positive Gamma quadratures, energy-speed comparison, sharp jump obstruction, flux and inventory factors. |
| Last updated | 11 December 2026 |

The N-404 homogeneous, fuel-free D/e buffer can reproduce the full nominal 1.5 s pressure curve through energy-conserving relaxation. Its fixed target pressure exceeds 959000 Pa, the core stays below 955137 Pa, and the needed rate is \(h'(t)/(P-h(t))\). The first difficulty in attaching it directly to the hot core occurs **already at ignition**. Tritons stream out of the hot gas through every stationary cut, with a one-way flux exceeding **\(1.23\times10^{25}\ {\rm m^{-2}s^{-1}}\)** and kinetic-energy flux above **\(5.93\times10^{10}\ {\rm W/m^2}\)** throughout the pulse. A transparent interface must transmit this actual phase density. Equal scalar pressure and zero signed particle or heat flux on both sides leave that condition unsatisfied. The following estimate uses no buffer momentum, density, collision schedule or material assumption. [Positive homogeneous control](shaped-wall-full-buffer-tracking.md) · [Underlying kinetic interface test](shaped-wall-buffer-transmission.md)

## The actual tritium trace on the full gate

At density \(n_0=5\times10^{19}\ {\rm m^{-3}}\) per original hot fuel species, the nominal core starts each species at a 15 keV isotropic Maxwell–Jüttner law. For tritons let \(M_\theta\) be the normalized momentum density proportional to \(e^{-K/\theta}\), where \(\theta\) is an energy. The actual distribution \(f_T\) generally departs from it. In the protected core \(E=0\), the static guide annihilates radial momentum laws, the common BGK clock is \(1\,{\rm s}^{-1}\), and the accepted reaction removes tritons. N-404 gives \(1-b(t)>0.975,\ 15\le\theta\text{ in keV}<30.1\); N-395's coarser 4.5 percent ceiling alone would give a weaker number. The single-triton nuclear loss \(\ell_T(t,p)\le(1.8\times10^{-21})n_D(t)\le0.09\,{\rm s^{-1}}\). In seconds the positive kinetic formula yields
\[
 \frac{f_T(t,p)}{n_0}\ge e^{-1.09t}M_{15}(p)
       +0.975\int_0^t e^{-1.09(t-u)}M_{\theta(u)}(p)\,du.
 \tag{1}
\]
No parent is counted again after nuclear loss. On a quadratic energy band beyond the incident cutoff the nuclear loss is exactly zero. Electron and deuterium kinetics in an adjoining buffer cannot produce tritons in this model. [Accepted kernel and kinetics](shaped-wall-coupled-collisional-burn.md) · [Nominal finite burn and temperature](shaped-wall-full-buffer-tracking.md)

Both speed \(v\) and \(Kv\) increase with momentum radius. Their expectations in \(M_\theta\) are nondecreasing in \(\theta\), because the derivative of the expectation is the covariance with \(K\) divided by \(\theta^2\). The covariance is nonnegative by pairing two independent draws. Thus (1) bounds either true moment below by its launch thermal value times \(n_0[e^{-1.09t}+(0.975/1.09)(1-e^{-1.09t})]\), at least \(n_0(0.975/1.09)\).

Here are the absolute normalizations. Put \(\vartheta=15(1.602176634\times10^{-16})\) joules, \(5.00\times10^{-27}<m_T<5.02\times10^{-27}\ {\rm kg}\), and \(c=299792458\ {\rm m/s}\). The radial number partition satisfies
\[
 Z_\vartheta\le(2\pi m_T\vartheta)^{3/2}
       [1+15y/8+15y^2/16],\qquad y=\vartheta/(m_Tc^2).
\]
Indeed the relativistic number Jacobian in \(x=K/\vartheta\) differs from the nonrelativistic gamma-\(3/2\) density by \((1+yx)\sqrt{1+yx/2}\le(1+yx)(1+yx/4)\). The bracket is below 1.00002 at 15 keV and below 1.00003 throughout the gate. With physical \(r=|p|\), \(v\,dr=dK\) and \(r^2=2m_TK+K^2/c^2\), the unnormalized numerators are
\[
 \begin{split}
 \int v e^{-K/\vartheta}\,d^3p
     &=4\pi(2m_T\vartheta^2+2\vartheta^3/c^2),\\
 \int Kv e^{-K/\vartheta}\,d^3p
     &=4\pi(4m_T\vartheta^3+6\vartheta^4/c^2).
 \end{split}
\]
These are positive quadratures using \(\int_0^\infty x^j e^{-x}dx=j!\). After dividing by the common partition the first is at least \(\sqrt{8\vartheta/(\pi m_T)}/1.00002>1.104\times10^6\ {\rm m/s}\). The second is at least \(2\vartheta\) times the first. The one-way normal cosine mean of a radial distribution is \(1/4\). Applying (1) now proves the stated fluxes, in either direction on a fixed cut, pointwise in time. Over the full gate the outward fluence exceeds **\(1.845\times10^{25}\) tritons/m²**. It counts crossings, including possible returns. [Radial Jacobian and occupation conventions](shaped-wall-magnetized-wall-refill.md) · [Lean quadratures and flux estimates](../../PlasmaLean/Design/CoreTritiumTransmission.lean)

## Which factor of two belongs on a moving interface?

Write \(n\) for the spatial normal from core toward buffer and \(u\) for the interface's signed normal speed in laboratory coordinates. In a distributional spatial join, a finite jump of phase density produces the surface measure \((v\cdot n-u)(f_{\rm out}-f_{\rm hot})\,dt\,dA\,d^3p\), with \(dA\) the physical area at that time. Ordinary volume collision and reaction terms and bounded Lorentz force provide no singular surface source. The zero set of \(v\cdot n-u\) has ordinary momentum volume zero for a massive species. If \(f_{\rm out,T}=0\), the target hot trace is therefore incompatible with a source-free join.

For a radial hot population and either weight \(w=1\) or \(w=K\), the total variation of the corresponding surface measure per lab area and time is
\[
 \int w |v\cdot n-u| f_T\,d^3p\ \ge\
 \int w |v\cdot n| f_T\,d^3p
 =2\int_{v\cdot n>0} w(v\cdot n) f_T\,d^3p .
\]
Pair opposite momenta to obtain the inequality. Consequently this **sum of the two unsigned moving contributions** exceeds \(2.46\times10^{25}\ {\rm m^{-2}s^{-1}}\) or \(1.186\times10^{11}\ {\rm W/m^2}\), respectively. For \(u=0\), each one-way contribution is exactly half the total. At a general \(u\), the outward moving contribution uses \((v\cdot n-u)_+\) and can be much smaller. Neither the factor of two nor the full transfer is a prediction of heat deposited at a material wall. [Transmission law at a moving surface](shaped-wall-buffer-transmission.md)

## Finite-width alternative: how much tritium occupies the transition?

Use a **stationary** fixed smooth core cut and outward distance \(z\) into the layered gas. Require an embedded tubular neighborhood covering the selected paths, \(\|\nabla^2z\|_{\rm op}\le2\ {\rm m^{-1}}\), \(E=0\), \(|B|\le5.2\ {\rm T}\), and regular characteristic traces. Keep directions with outward cosine at least 0.8, whose one-way cosine integral is \((1-0.8^2)/4=0.09\). Two quadratic momentum energy bands \(E_0=r^2/(2m_T)\) give different strength and survival hypotheses.

* **Moderate band, 15–30 keV.** With \(G_{15}\) the normalized Gaussian in momentum, each \(M_\theta\ge (15/30.1)^{3/2}G_{15}/1.00003\) since \(K\le E_0\) and \(\theta\ge15\) keV. Equation (1) gives \(f_T\ge0.31 n_0G_{15}\). Under \(G_{15}\) the density of \(E_0\), in keV, is \(2\sqrt{E_0/15}\,e^{-E_0/15}/(15\sqrt\pi)\). Its mass on this band exceeds \(2e^{-2}/\sqrt\pi>0.152\). The relativistic speed lies between \(9.7\times10^5\) and \(1.4\times10^6\ {\rm m/s}\). Thus the true outgoing flux in this cone and band exceeds **\(2.0\times10^{23}\ {\rm m^{-2}s^{-1}}\)** at every time.
* **Nuclear-loss-free band, 201–210 keV.** This is outside the N-256 incident selection at all field-preserved radii. Also \(K>200\) keV and \(u_T(\theta)=\mathbb E_\theta K\le3\theta<91\) keV, so \(M_\theta(p)\) is increasing on the whole temperature range at each selected \(p\), by \(\partial_\theta\log M_\theta=(K-u_T(\theta))/\theta^2\). With unit loss from BGK alone, this gives \(f_T\ge0.975 n_0 M_{15}\ge0.974 n_0G_{15}\) throughout. The Gaussian mass exceeds \((2/\sqrt\pi)\sqrt{201/15}\,e^{-14}(9/15)>2.0\times10^{-6}\). Speeds lie between \(3.57\times10^6\) and \(3.7\times10^6\ {\rm m/s}\). The cone flux exceeds **\(3.12\times10^{19}\ {\rm m^{-2}s^{-1}}\)**, independent of any exterior deuterium density.

For one ns, the outward cosine stays above 0.625, because the triton direction rotates at most \(e|B|/m_T<1.67\times10^8\ {\rm s^{-1}}\), and the distance normal rotates at most \(2v\) per second in SI units. Thus a selected departure does not return to the core during this window. It remains in \(0<z<1.4\) mm for the moderate band or \(0<z<3.7\) mm for the higher band. For any observation time from 1 ns to 1.5 s, count all departures in the preceding ns. The map to their current phase positions is injective on the unscattered histories because their last core crossing is unique. Liouville transport gives the bulk volume element \((v\cdot n)\,dt_{\rm dep}\,dA\,d^3p_{\rm dep}\). Use the positive surviving part of the mild transport solution. If \(\sigma\) lower-bounds its surviving fraction, the inventory, per unit covered **core surface area**, exceeds
\[
 (2.0\times10^{14})\sigma\ {\rm tritons/m^2}\quad(1.4\ {\rm mm}),\qquad
 (3.12\times10^{10})\sigma\ {\rm tritons/m^2}\quad(3.7\ {\rm mm}).
\]
The two \(\sigma\)'s can differ. The gas inventory is integrated over the region reached by departures from the observed patch, with lateral flight allowed. A thin patch's own normal columns alone need not contain all these particles. For a narrower layer use the residence time \(\tau=\min(1\ {\rm ns},\, L/v_{\max})\) and replace the displayed stocks by the respective outgoing flux times \(\tau\sigma\), at times \(t\ge\tau\). This stock measures particles resident simultaneously; cancellation of the *signed* fluxes on the core cut does not remove it. [First-flight comparison](shaped-wall-finite-gap-triton-dose.md) · [Characteristic phase-volume and source weights](shaped-wall-variable-target-refill.md)

For the moderate band, one valid \(\sigma\) is a lower bound on \(\exp[-\int(\nu_T+1.8\times10^{-21}n_D)\,dt]\) along the paths, with \(n_D\) in \({\rm m^{-3}}\). For example \(n_D\le6\times10^{22}\ {\rm m^{-3}}\) and \(\nu_T\le10^6\,{\rm s^{-1}}\) throughout one ns give \(\sigma>0.998\). For the high band only the actual BGK attenuation is needed since fusion cannot remove its tritons. A finite, path-integrable rate gives strictly positive tritium stock on a positive-measure family even without a common rate ceiling. The uniform numerical floor scales with its measured survival. Strong scattering, a material separator, loss of the actual hot trace at the cut, or a sufficiently distant fuel-free region changes the estimated transfer. A true spatial transition must carry both the required returning core-side distribution and these transmitted particles. [Thermal access through a visible finite gap](shaped-wall-thermal-tail-access.md) · [Independent material-side obstruction](shaped-wall-buffer-energy-defect.md)
