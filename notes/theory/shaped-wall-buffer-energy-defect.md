# Energy conservation forces fast particles in every radial tracking buffer

| Field | Value |
| --- | --- |
| ID | N-409 |
| Kind | Relativistic moment separation, short-flight wall obstruction and energy-import alternative |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-256 accepted D–T law, N-285 peak incident-flux contract, N-297 late hot pressure, N-386 conservative radial buffer, N-395 hot burn ceiling, N-404 nominal tracking, N-407 first-flight and area comparison |
| Requires | A homogeneous D/e buffer with conserved charged kinetic-energy density, maintaining the specified early and later scalar pressures. First-hit costs use its actual physical outgoing trace, the stated curvature and field bounds, and the indicated flight survival in the separate transition to the measured material. |
| Produces | A pressure cost above each Lorentz cutoff with no assumption on counts or launch support, obstruction for radial buffers feeding layers up to 210 μm, quantitative angular suppression, and a net energy cost for a lower-energy alternative |
| Status | The physical pressure and characteristic identifications are manuscript proofs. Lean checks the mass-shell identity, integrated split, pressure and angular costs, flight parameters, and an actual N-285 prefix rejection. |
| Last updated | 11 December 2026 |

**Changing only the radial momentum spectrum or number density cannot repair a conservative tracking buffer placed sufficiently close to the material.** Every homogeneous D/e buffer which reaches a later pressure of 637 kPa and matches the original core early in the pulse must carry over 107 kPa of its early pressure in particles with Lorentz factor at least 1.3. Radial emission of that component sends more than **3 J/m²** to a fully covered wall within **2 ps** across an 80 μm layer under the nominal field and loss bounds. The operating allowance is **\(1.2\times10^{-9}\ {\rm J/m^2}\)** on that interval. A second choice of cutoff and angle excludes layers up to **210 μm**, also without a prescribed buffer spectrum. [Pressure trajectory](shaped-wall-full-buffer-tracking.md) · [First-hit transport test](shaped-wall-buffer-transmission.md) · [Lean verification](../../PlasmaLean/Design/BufferEnergyDefect.lean)

## A distribution-independent price for the pressure rise

Use the raw scalar pressure \(p=\sum_s\int p_{\rm mom}\cdot v_s\,f_s/3\) in the laboratory frame. Write \(U\) for charged kinetic-energy density in J/m³ and \(D=U-3p/2\) for the mass-shell defect. For each massive particle with Lorentz factor \(\gamma\), kinetic energy \(K\) and stress weight \(w=p_{\rm mom}\cdot v/3\),
\[
 K-\tfrac32w=\tfrac32\frac{\gamma-1}{\gamma+1}\,w,\qquad
 K=\frac{3\gamma}{\gamma+1}w .
\]
These identities extend through zero momentum by multiplication by \(w=0\). Each defect is nonnegative, so a later pressure \(p_{\rm late}\) requires \(U_{\rm late}\ge1.5p_{\rm late}\). If the homogeneous fuel-free population conserves its kinetic-energy density, this much energy is present at each earlier time. At the original \(480652.9902\) Pa launch, reaching \(637000\) Pa requires a starting defect of at least **234520 J/m³**.

Given \(\Gamma\ge1\), let \(p_F\) be the earlier actual pressure from all particles with \(\gamma\ge\Gamma\). Bound the defect coefficient on its complement by \(1.5(\Gamma-1)/(\Gamma+1)\), and everywhere by 1.5. Integrating these two bounds gives
\[
 \boxed{\displaystyle p_F\ge \frac{\Gamma+1}{2}\,p_{\rm late}-\Gamma p.}                 \tag{1}
\]
This statement is independent of angular symmetry, particle numbers, launch cohorts and collision history. It applies at a particular buffer location if the stated conserved energy and pressure data apply there. A spatially varying shell can exchange kinetic energy between its locations, and does not acquire this hypothesis from a bulk readout elsewhere.

Lean now derives (1) from two arbitrary nonnegative particle measures, which may live on different phase spaces and have different counts or species. The theorem integrates the actual mass-shell weights for kinetic energy and raw pressure. It restricts the earlier pressure integral to the measurable set of particles with Lorentz factor at or above the cutoff. The signed-energy version uses the difference of the two measured energy integrals. Equal energy integrals give (1) directly. The corresponding declarations are `two_measure_fast_pressure` and `conserved_measure_fast_pressure`. [Formal mass-shell moment comparison](../../PlasmaLean/Design/BufferEnergyDefect.lean)

The nominal core satisfies \(p<480665\) Pa through \(4\,\mu{\rm s}\). Indeed N-404 gives \((U_h-D_h)\le90.001+3562b\) in keV per original hot pair, and the N-395 microscopic upper bound gives \(b\le0.0341t\). Multiplying by \((2/3)(5\times10^{19})(1.602176634\times10^{-16})\) suffices. The late nominal core exceeds 637000 Pa. Consequently **at every one of these early times** a tracking buffer has \(p_F>107000\) Pa at \(\Gamma=1.3\) and \(p_F>26500\) Pa at \(\Gamma=1.8\). The exact lower values using 480665 Pa are 107685.5 and 26603 Pa. If only a later pressure of 636000 Pa is known, the lower cut still gives more than 106000 Pa. The bound is on the evolving population itself. Arbitrarily rapid energy-conserving relaxation *inside* the homogeneous buffer cannot remove it. [Early pressure inequality](shaped-wall-full-buffer-tracking.md) · [Late nominal pressure](shaped-wall-reactive-field-slew.md)

## An energy-import alternative

If the buffer gains net kinetic-energy density \(G=U_{\rm late}-U\) between the measurements, the right side of (1) decreases by \((\Gamma+1)G/3\). In particular, a launch supported at \(\gamma\le1.3\) and \(p\le480653\) Pa has \(U\le(3\cdot1.3/2.3)p\), including any mass at the cutoff itself. Reaching 637000 Pa requires
\[
 G\ge1.5(637000)-\frac{3(1.3)}{2.3}480653>140479\ {\rm J/m^3}.
\]
Even if all 1.5 seconds are available, this is a mean net energy addition above **93.65 kW/m³**. It is the local kinetic energy delivered after all losses and exports. Converting external, field or transported energy into this amount requires an identified source and a consistent operating ledger.

## First material arrivals for two choices of cutoff

Suppose the *actual outgoing trace* of the buffer is radial on the surface \(d=L\), where \(d\) is inward distance from the measured material. Assume a regular covered normal tube, \(\|\nabla^2d\|\le100\ {\rm m}^{-1}\), \(E=0\), and \(|B|\le5.2\) T. These are testable local hypotheses on the original smooth shaped family at sufficiently large finite dilation. For a marked departure let \(\mu=-\hat p\cdot\nabla d\ge a\). A particle of Lorentz factor at least \(\Gamma\) has speed at least \(c\sqrt{1-\Gamma^{-2}}\) and \(K/|p|\ge c\sqrt{(\Gamma-1)/(\Gamma+1)}\). Before scattering its magnetic rotation rate obeys
\[
 |\dot{\hat p}|\le\frac{|q|B_{\max}}{\gamma m_s}\le
              \frac{(1.76\times10^{11}\ {\rm C/kg})(5.2\ {\rm T})}{\Gamma}.
\]
The electron gives the least rigidity among D/e. Adding \(c\|\nabla^2d\|\) bounds the change in outward projection by \(\Omega\) per second. Until time \(\tau\) with \(a-\Omega\tau>0\), each marked particle stays transverse and travels a normal distance at least \(v_{\min}(a\tau-\Omega\tau^2/2)\) unless it hits the material first. Its kinetic energy is conserved on this magnetic segment. A deuteron at these Lorentz factors is far above the 200 keV incident acceptance of the specified fusion channel. A change in D density or hidden tritium populations cannot eliminate this marked D component by that reaction. [Physical crossing and area normalization](shaped-wall-buffer-transmission.md) · [Accepted interaction](shaped-wall-collisional-thermal-burn.md) · [Electron charge and mass](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf)

| \(\Gamma\) | \(p_F\) lower bound | \(a\) | \(\Omega\) upper bound | \(\tau\) | Tested \(L\) | Radial outward flux on the inner surface |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1.3 | 107000 Pa | 0.80 | \(7.35\times10^{11}\ {\rm s^{-1}}\) | 1 ps | 80 μm | \(>3.11\times10^{12}\ {\rm W/m^2}\) |
| 1.8 | 26500 Pa | 0.97 | \(5.4\times10^{11}\ {\rm s^{-1}}\) | 1.7 ps | 210 μm | \(>1.86\times10^{11}\ {\rm W/m^2}\) |

For the first cut one can use \(v_{\min}=0.63c,\ K/|p|\ge0.36c\); for the second use \(0.83c\) and \(0.53c\). The two guaranteed normal reaches exceed 81.68 and 216.15 μm. A radial cohort gives an outward energy flux in its marked cap of at least \((3/4)(1-a^2)\inf(K/|p|)p_F\), using the mean directional cosine restricted to that cap. N-407's 350 m estimate used the separately prescribed \(1000m_Tc\) launch shell. The present bounds use only the observed pressure rise in (1). They have no input minimum launch momentum or prescribed particle counts.

Normal-coordinate launch area per unit material area exceeds \((1-L\kappa)^2\), hence 0.98 and 0.95, respectively, at these tested widths (with equality allowed in the Jacobian estimate). With a material-normal footpoint patch of fractional area \(\eta\), the energy sent over \(t_{\rm send}\) seconds is at least \(\eta J_{\min}t_{\rm send}Q_{\rm out}\) per unit full material area. The first-hit map counts its actual arrivals by \(t_{\rm send}+\tau\). At unit transition relaxation the unscattered survival is at least \(e^{-\tau}>0.999\) in each case. Thus for \(t_{\rm send}=1\) ps, full coverage delivers over **3 J/m² by 2 ps**, or **0.17 J/m² by 2.7 ps** in the thicker tube. The corresponding contract allowances are \(1.2\times10^{-9}\) and \(1.62\times10^{-9}\ {\rm J/m^2}\). In the shorter tube the first \(2\,\mu{\rm s}\) of departures deliver over **6.10 MJ/m²** by \(2\,\mu{\rm s}+1\,{\rm ps}\), where exact outward flux gives the displayed rounding. These are positive first impacts; specular energy returning to the plasma does not reduce gross incidence. [Operating contract and prefix test](shaped-wall-buffer-gain-duration.md) · [Native finite-pulse rejection](../../PlasmaLean/Design/BufferEnergyDefect.lean)

## How far can the outgoing distribution depart from radial?

Keep (1) at the possible emitting boundary but allow a general direction law. Radialize each actual species at each momentum radius, position and departure time, preserving its radial spectrum, pressure contribution and local count. Let \(H_{\rm iso}\) be the resulting hypothetical sent energy in the selected outward cone from the covered patch, measured per unit **full material area**. Write
\[
 \chi=\frac{H_{\rm sent,actual}}{H_{\rm iso}},\qquad
 \bar s=\frac{\int \text{flight survival}\ dH_{\rm sent,actual}}{H_{\rm sent,actual}} .
\]
When no tagged energy leaves, set the product \(\chi\bar s=0\). The first-arrival energy bound is \(\chi\bar s H_{\rm iso}\). In the 80 μm case over the first \(2\,\mu{\rm s}\), \(H_{\rm iso}\ge\eta(0.98)(2\times10^{-6})(3.11\times10^{12})\ {\rm J/m^2}\). The permitted prefix integral is at most \(600(2\times10^{-6}+10^{-12})\ {\rm J/m^2}\). Consequently
\[
 \boxed{\eta\,\chi\,\bar s<2\times10^{-10}.}
\]
For a radial trace \(\chi=1\); for a fully covered weakly attenuating layer this instead directly prices the angular depletion required at the physical emitting surface. It compares actual outward energy with the radial counterpart on the *same spectrum and patch*. It does not assume that an anisotropic stationary solution exists. An imported energy supply, a distant material surface, strong transition attenuation, low spatial coverage, or a sufficiently anisotropic outgoing distribution changes a distinct measured input. The tests require the buffer distribution at the designated interface and do not assert that a homogeneous protected interior extends to it.

## Keeping the preparation fixed when the gate is shortened

For a design prepared to follow the later core, \(U(0)\ge955500\ {\rm J/m^3}\) is a launch requirement. Keep this initial energy when testing a proposed shorter gate. Conservation gives \(U(t)\ge955500\) immediately, independently of whether that shot is run until it reaches the high-pressure readout. If its early pressure tracks the same nominal core as long as the gate is open, the proof of (1) with \(U\ge1.5(637000)\) gives the same two high-energy floors. For a gate lasting at least \(4\,\mu{\rm s}\), send the 210 μm cohort for \(3.5\,\mu{\rm s}\). All selected first hits arrive before \(4\,\mu{\rm s}\), delivering at least
\[
 \eta(0.999)(0.95)(3.5\times10^{-6})(1.86\times10^{11})
 >617000\eta\ {\rm J/m^2}\quad(\eta>0).
\]
This exceeds N-408's sufficient \(577000\eta\) criterion. Thus N-408's same-state, *all-duration* exclusion also holds for this new class with coverage \(\eta\ge4.16\times10^{-9}\) and the nominal loss assumption. On gates shorter than \(4\,\mu{\rm s}\) its independent whole-device fusion argument needs paid startup of at least 90 keV per original hot pair, overlap at most \(6\times10^{22}\ {\rm m^{-3}}\) per original hot pair in the specified time average, microscopic rate at most \(1.8\times10^{-21}\ {\rm m^3/s}\), and release at most 17600 keV per birth. Under those inputs short gates fail absorbed breakeven regardless of wall transport. The long and short tests apply to the *same initial inventory*. Preparing a different state when shortening the gate requires checking its energy and fusion accounts anew. [Duration and fuel-overlap argument](shaped-wall-buffer-gain-duration.md) · [Native all-duration composition](../../PlasmaLean/Design/BufferEnergyDefect.lean)
