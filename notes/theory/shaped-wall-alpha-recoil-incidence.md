# Wall incidence of the alphas paired with useful neutron recoil

| Field | Value |
| --- | --- |
| ID | N-399 |
| Kind | Signed two-body recoil, first-impact kinetic comparison and finite-pulse exclusion |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-256 accepted incident channel, N-258 two-body bounds, N-275 matched mixture, N-285 material flux contract, N-362 physical characteristic traces, N-392/N-395 changed material preparation and N-398 curved collar momentum balance |
| Requires | The maintained N-398 cold belt, its stress and momentum bounds, the sufficiently dilated prescribed 5 T guide, the same physical wall readout, and isotropic center-of-momentum daughter emission conditional on each accepted pair. The nominal case has zero electric field, zero total charged current, momentum-conserving scattering, no other momentum source and unit alpha relaxation. |
| Produces | A 5,604 J/m² lower bound on gross material energy when the necessary inward impulse comes solely from D–T births, and the alternate force required under the 900 J/m² operating allowance |
| Status | The reaction and kinetic first-impact reduction is a manuscript proof. Lean proves the angular integrals, projected-momentum and speed bounds, integrated impulse and energy inequalities, and failure of the actual finite-pulse contract. |
| Last updated | 11 December 2026 |

**The maintained dense wall belt cannot run for the full nominal 1.5 seconds on neutron recoil alone.** The material would receive more than **5,604 J/m²** from first alpha impacts alone. The pulse contract allows **900 J/m²** of gross incidence integrated over that time. Hidden interior ion or ash populations and unequal directional distributions of the incident parents are allowed subject to the N-398 pressure and momentum measurements. At nominal alpha survival, meeting the wall cap requires an additional inward impulse exceeding **\(1.175\times10^{-4}\ {\rm Pa\,s}\)** per unit material area in the tested collar. [Curved collar momentum test](shaped-wall-curved-belt-momentum.md) · [Protected pressure trajectory](shaped-wall-core-pressure-window.md) · [Lean finite-pulse obstruction](../../PlasmaLean/Design/AlphaRecoilIncidence.lean)

## Which births help the charged momentum balance?

Write \(d\) for inward physical distance from the material, \(n=-\nabla d\) for the outward unit normal of the nearest material point and \(A\) for total material area. The N-398 test field is \(X=\chi\nabla d\), \(0\le\chi\le1\), supported where \(0\le d\le1.7\) nm. It uses an approximately 5 T tangent harmonic guide, the maintained low-energy electron belt with its first-flight survival and the bounds on the total wall and interior normal stresses, the charged momentum stored in this slab, and the curvature error. In particular, it admits hidden positive interior stresses compatible with those bounds. Over the prefix from 8 ps after launch until 10 fs before the operating gate closes, its signed inward charge-source impulse per area obeys
\[
 I_{\rm total}=\frac1A\int X\cdot F_{\rm charged}\,dx\,dt>1.4\times10^{-4}\ {\rm Pa\,s}.
\]
The two omitted endpoint intervals are included in N-398's proved margin. With \(E=0\), \(j=0\) and pointwise total momentum matching by a common BGK operator, neither electromagnetic forces nor scattering supply a contribution. Charge conservation and four-momentum conservation in an accepted birth leave the charged mixture a momentum change \(-p_n\), where \(p_n\) is the **lab** neutron birth momentum. No return of neutron momentum to the gas is included in this channel. [Mixture and electromagnetic equations](shaped-wall-causal-burn.md) · [Collar test and finite storage](shaped-wall-curved-belt-momentum.md)

Fix an incident pair, with total lab momentum \(P\), invariant total energy \(W\), boost vector \(\beta\), and \(\gamma=(1-|\beta|^2)^{-1/2}\), using \(c=1\). Conditional isotropy implies vanishing spatial mean in the CM frame for both daughters. Boosting the neutron four-vector gives
\[
 \mathbb E[p_n\mid D,T]=\gamma E_n^*\beta=(E_n^*/W)P .
\]
Consequently a pair contributes a **positive** signed impulse only if \(P\cdot n>0\). Keep these pairs and discard the others; the retained positive terms bound the signed sum from above. This conditioning is on the pair before an emission direction is drawn, so the conditional emission law remains isotropic for each retained birth.

On the support of the N-256 reaction the quadratic incident energies \(|p_i|^2/(2m_i)\) are below 0.2 MeV. The nuclear mass energies are below 1876 MeV for D and 2809 MeV for T. Thus \(|P|<27.4+33.6=61\ {\rm MeV}/c\). Further \(W>4680\) MeV and \(E_n^*<\sqrt{940^2+165^2}<955\) MeV. With \(1\ {\rm MeV}/c<5.345\times10^{-22}\ {\rm kg\,m/s}\), the entire magnitude of the conditional mean neutron momentum is below \(p_{\max}=6.7\times10^{-21}\ {\rm kg\,m/s}\). Individual neutron momenta are much larger; the exact cancellation applies to the ensemble-valued kinetic source. Let \(N_+\) be the number of births with \(P\cdot n>0\) in the support of \(X\) over the prefix, divided by \(A\). Dropping \(\chi\) gives
\[
 I_{\rm nuclear}\le p_{\max}N_+ .
\]
There is no independence assumption between incoming energy, incidence angle, surface position or time in this comparison. [Accepted channel and CM bounds](shaped-wall-coupled-collisional-burn.md) · [CODATA masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

## A first material hit for almost half the daughters

For each retained pair, write the CM alpha momentum as \(p_*\omega\), \(|\omega|=1\), and choose \(\omega\cdot n\ge0.02\). Isotropy gives this cap probability \(0.49\). Its normalized mean direction is \(0.51n\), by azimuthal integration and the uniform cosine law. In the lab
\[
 p_{\alpha}=p_*\omega+(\gamma-1)p_*(\omega\cdot\hat\beta)\hat\beta
                     +\gamma E_\alpha^*\beta .
\]
The last term has nonnegative outward projection for retained births. The absolute normal error due to the middle term is below \(0.00012(165)\ {\rm MeV}/c\), using N-258's \(|\beta|<0.015\). Since \(p_*>160\ {\rm MeV}/c\), the outward normal component exceeds \(3.18\ {\rm MeV}/c\). The lab alpha energy is below 3750 MeV, so its initial speed toward the material exceeds \(254000\ {\rm m/s}\).

Take the same sufficiently large dilation in the N-398 family, with a regular signed-distance tube to \(4\,\mu{\rm m}\), \(\|\nabla^2d\|_{\rm op}\le1\ {\rm m^{-1}}\) there and \(|B|\le5.2\) T. These fixed local choices hold simultaneously with its sharper collar estimates. Up to an impact, \(|\ddot d|\le\|\nabla^2 d\|\,c^2+(|q_\alpha|/m_\alpha)|B|c<1.7\times10^{17}\ {\rm m/s^2}\), using \(|q_\alpha|/m_\alpha<5\times10^7\ {\rm C/kg}\). The entire flight of length at most \(c(10\,{\rm fs})<3.0\,\mu{\rm m}\) remains in that tube until impact. Over 10 fs the inward distance decreases at more than \(252000\ {\rm m/s}\), a distance exceeding 2.52 nm if no wall were reached. Every marked alpha starts within 1.7 nm and therefore makes a strictly transverse first hit within 10 fs. The proof uses the actual shaped material even when its normal changes during flight.

With \(E=0\), magnetic flight conserves the alpha kinetic energy. Its mean over the retained cap at this fixed pair is
\[
 \mathbb E[K_\alpha\mid{\rm cap},D,T]
 =K_\alpha^*+(\gamma-1)E_\alpha^*+0.51\gamma p_*\beta\cdot n
 \ge K_\alpha^*>\frac{160^2}{7478}\ {\rm MeV}>3.42\ {\rm MeV}.
\]
The denominator bounds \(E_\alpha^*+m_\alpha\) using the original two-body mass bounds. This **cap-mean** bound permits individual energies below 3.42 MeV. Unit-frequency removal into the alpha BGK relaxation pool leaves the unscattered part with survival \(e^{-\Delta t}>0.999\). More generally a common lower bound \(s_\alpha\) on survival along these first flights gives the same comparison with \(s_\alpha\) in place of 0.999. Direction-dependent attenuation is allowed above this lower bound. The electron survival and the other N-398 premises must hold separately.

## Integrating the true incidence and testing the pulse contract

Each retained birth cone supplies a positive part of the alpha solution. Transport its unscattered component to its first material impact. The phase-space characteristic change of variables from volume and flight time to surface area, arrival time, and momentum uses \(|v\cdot n_{\rm hit}|\), exactly the incoming flux weight. Equivalently apply the positive mild solution to the first-hit map and push the birth count forward. This counts each marked source once and applies to an inhomogeneous birth density integrated over time. Strict transversality removes the grazing ambiguity. A specular return after that hit can supply further gross incidence. The lost ten femtoseconds in the source test allow the counted first impacts to be measured before gate closure, even for births very close to the end of the prefix. No assumption on the birth rate during the omitted final interval is needed. Using the full material area for both integrals gives without any second area Jacobian
\[
 H_{\rm actual}\ \ge\
   s_\alpha(0.49)(3.42)(1.602176634\times10^{-13})\,N_+
   \quad {\rm J/m^2}.
\]
Here \(H_{\rm actual}\) is the gate integral of material-area-mean **gross incoming** charged energy flux in the chosen model. Normal reflection reverses momentum while preserving energy, so deposited wall heat alone would be a different readout. The finite-pulse specification uses peak incident heat flux on the same material, which dominates this mean. [Physical characteristic traces](shaped-wall-characteristic-aperture.md) · [Forward flux counting](shaped-wall-emitted-wall-returns.md) · [N-285 operating point](shaped-wall-protected-pulse-performance.md)

If D–T recoil is the sole bulk source and \(s_\alpha=0.999\) is a lower bound on first-flight survival, the preceding inequalities give \(H_{\rm actual}>5604\ {\rm J/m^2}\). If the whole-pulse operating budget holds, \(H_{\rm actual}\le900\ {\rm J/m^2}\), the nuclear recoil is at most \(2.249\times10^{-5}\ {\rm Pa\,s}\). All other forces must then supply more than \(1.175\times10^{-4}\ {\rm Pa\,s}\) of **inward signed** impulse in this same layer. Even a uniform \(s_\alpha=0.161\) suffices for the recoil-only contradiction under the remaining hypotheses. These deductions allow arbitrary parent populations and arbitrary nonnegative bulk birth-rate histories. An unresolved Lorentz force, neutron momentum deposition, imposed mechanical force, a different angular trace or a different preparation can change the tested balance. This rules out the maintained N-392/N-395 belt on the N-398 nominal field and collision model. Deciding all positive wall spectra allowed by the operating diagnostics requires an additional trace or kinetic rigidity result.

The Lean theorem \(\mathtt{no\_operating\_pulse}\) integrates the wall field of the actual N-285 history. Its measurable interval integral is at most \(600(1.5)=900\ {\rm J/m^2}\) under \(\mathtt{FinitePulsePerformance.maintained}\). The proof combines this with N-398's shortened-prefix storage bound and the two birth-count inequalities. The Lorentz boost and conditional angular reduction, physical transport from each birth to the wall, and the identification of the areas and fluxes with the measured history are the manuscript steps feeding those inequalities. [Native declarations](../../PlasmaLean/Design/AlphaRecoilIncidence.lean)
