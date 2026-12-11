# The original dense cold fuel does not supply the missing fusion yield

| Field | Value |
| --- | --- |
| ID | N-415 |
| Kind | Relativistic pair-tail estimate, ash feedback bootstrap, protected annulus and whole-device gain obstruction |
| Addresses | G-2, G-8, G-10, Q-39 |
| Depends on | N-256 accepted reaction, N-275 conservative kinetic sources, N-379 cold loading, N-380 positive reference and rate ceiling, N-383 staged interpolation, N-389 local comparison, N-395 protected hot burn ceiling and N-414 whole-device energy budget |
| Requires | Original fuel counts and cold/fast launch supports, common unshifted conservative BGK gains and the stated microscopic channel. The geometric example uses zero electric work in its causally protected plateaus and a closed tritium inventory. The gain conclusion adds N-414's equal endpoint pressure, whole-device billing and zero spare energy. |
| Produces | The dense homogeneous cold reservoir yields fewer than \(4.35\times10^{10}\) reactions/m³ in 1.5 s at any nonnegative relaxation history. A smooth, sufficiently enlarged fuel-rich shaped loading then has absorbed gain below 1.583, including every possible transition birth. |
| Status | The Jüttner integral, characteristic comparison, protected geometry and particle ledger are manuscript reductions. Lean checks their scalar estimates, the continuous first-crossing argument, the actual volume and inventory margins and the resulting gain ceiling. |
| Last updated | 11 December 2026 |

Returning tritium to the cold buffer increases its fuel density by two orders of magnitude relative to the core, but its matched ions remain too cold to produce the missing reactions. The original homogeneous fuel-rich loading burns fewer than **\(4.35\times10^{10}\) pairs per m³ in 1.5 s**, or \(8.7\times10^{-10}\) of the hot core's reference pair density. The estimate permits arbitrary finite integrated BGK relaxation, includes regenerated fuel and alpha heating, and holds even before imposing the material heat limit. In the protected geometry below, all other exterior regions taken together start with fewer than **0.000643 tritons per protected hot pair**. N-414's operating-energy inequality then rules out absorbed gain **1.583** and hence the target **1.69**. [Original cold and hot populations](shaped-wall-weak-angular-pulse.md) · [Exterior energy budget](shaped-wall-exterior-burn-budget.md)

## Counting a rare accepted pair

Write \(n_*=1.505\times10^{22}\ {\rm m^{-3}}\), \(n_f=n_*/2\), \(n_0=5\times10^{19}\ {\rm m^{-3}}\), \(p_*=480652.9902\) Pa and \(e_k=1.602176634\times10^{-16}\ {\rm J/keV}\). The initial D/T/e counts are \(n_f,n_f,n_*\), with zero ash. Each old fuel population has an eligible cold ball with \(K<0.001\) keV and a separate fast shell beyond the incident 200 keV cutoff. These bounds have ample margin for the original cold balls and their smooth approximations. Use the actual independent local parent measures of the model, conditionally isotropic daughter emission, no fueling or work in the homogeneous comparison, and a common nonnegative locally integrable relaxation rate \(\nu(t)\). The initially radial reservoir has zero common tilt throughout; the local N-380 reacting reference with reversal-even fast shells has the same scalar ledgers and unshifted thermal gains. Every collision term other than the matched BGK gain is a loss for a D or T parent. [Original balls and pressure shells](shaped-wall-gyrotropic-isobaric-slab.md) · [Reacting source and microscopic ceiling](shaped-wall-reacting-weak-wall-refill.md)

Let \(b(t)\) count events per cubic metre. The charged count is \(2n_*-b(t)\). The charged kinetic energy density is at most \(3p_*+6700e_k b(t)\), since each accepted alpha is born below 6700 keV, both parents are debited, and BGK preserves charged energy. At matched temperature \(\theta\) in keV every Jüttner species has mean energy at least \(1.5\theta\). Therefore, up to the first time \(b=10^{-4}n_0=5\times10^{15}\ {\rm m^{-3}}\),
\[
 \theta\le
 \frac{3p_*+6700e_k(5\times10^{15})}
 {1.5(2n_*-5\times10^{15})e_k}
 <0.201\ {\rm keV}.
\]

At each fuel species test the truncated exponential moment \(M_s=\int_{K\le200} e^{4.5K}f_s\,d^3p\), with \(K\) in keV. A normalized unshifted Jüttner draw at \(\theta\le0.201\) contributes less than 35 to this moment. Indeed write \(m=m_sc^2\) in keV and \(E_0=|p|^2/(2m_s)\) in matching energy units. On the accepted support,
\[
 K\le E_0=K(1+K/(2m))\le1.000056K
\]
since both fuel rest energies exceed \(1.8\times10^6\) keV. The partition \(Z(\theta)\) is bounded below by the Gaussian one at \(\theta\), because \(K\le E_0\) on all momenta. In the numerator the positive coefficient \(1/\theta-4.5\) and \(K\ge E_0/1.000056\) give a Gaussian upper integral even after extending the integral to all momenta. Its ratio to the lower Gaussian partition is at most
\[
 \left(\frac{1.000056}{1-4.5\theta}\right)^{3/2}<35 .
\]
The old eligible population contributes less than \(e^{0.0045}n_f\) at launch. Its unrefreshed weight is \(e^{-\Lambda(t)}\), and the total mass of the BGK mixture weights is \(1-e^{-\Lambda(t)}\), \(\Lambda(t)=\int_0^t\nu\). Every species gain carries at most \(n_f\) particles per full redraw. Dropping the nonnegative reaction losses thus gives \(M_D,M_T\le35n_f\). This includes old–new pairs and refreshes at distinct source temperatures, without an assumption of instantaneous thermal equilibrium. [Jüttner and Gaussian kinetic comparison](shaped-wall-core-pressure-window.md)

The accepted invariant centre-of-mass excess is at least 8 keV. Total lab parent energy is at least the invariant pair energy, so \(K_D+K_T\ge8\) on every accepted pair. On both incident supports the acceptance indicator is bounded by \(e^{-36}e^{4.5K_D}e^{4.5K_T}\). The microscopic kernel everywhere is at most \(1.8\times10^{-21}\ {\rm m^3/s}\). Independence of the actual two parent measures gives
\[
 b(t)\le 1.5(1.8\times10^{-21})(35n_f)^2 e^{-36}
 <4.35\times10^{10}\ {\rm m^{-3}}
\]
through the bootstrap interval. Burn is nondecreasing and continuous. Its first crossing of \(5\times10^{15}\) would satisfy the same much smaller bound, so there is no such crossing on the gate. The tritium-free variant has zero births on a protected domain. [Accepted kinetic channel](shaped-wall-collisional-thermal-burn.md) · [Control in a tritium-free domain](shaped-wall-synchronized-buffer.md)

## What can be concluded in the shaped vessel?

**Exact cold annulus.** Use the ordinary circular-torus minor radius \(r\) in units of the minor scale \(\ell\). Take a sufficiently weak actual wall between \(r=0.9999999\) and \(1.0000001\). Let the protected thermal hot region \(H\) extend to \(r_h=0.6600000\). Put homogeneous cold radial D/T/e, with the original total pressure and energy-rich shell, throughout the annulus \(C\) between \(r_-=0.6600005\) and \(r_+=0.9999995\). Continue the hot data at least \(1.1\times10^{-7}\ell\) beyond the hot cut and the same cold data at least that far past **both** cold cuts. Smoothly interpolate the intervening data, for instance with N-383's staged exchange. Beyond the last protected collar one may use the original angular wall loading. Keep the initial tritium count in the two exceptional regions at most \(n_f=150.5n_0\) everywhere. A smooth interpolation of those stated populations satisfies the count bound. The nominal hot rate and the homogeneous cold time schedule must each extend across their protected causal neighborhoods. [Staged exchange](shaped-wall-staged-pressure-production.md) · [Hot and cold domains of dependence](shaped-wall-causal-burn.md)

Choose \(cT/\ell\le10^{-7}\), \(T=1.5\) s, so \(\ell\ge4.50\times10^{15}\) m suffices. **This is an astronomical finite-dilation example, not an engineering scale estimate.** The physical minor radius is a distance to the central ring and is 1-Lipschitz. No backward characteristic from the three cuts, \(H\), or \(C\) can reach different initial/source data during the gate. With \(E=0\), radial homogeneous distributions solve the magnetic kinetic equation even for the spatially varying guide, because its momentum derivative rotates the momentum sphere. The actual hot and cold solutions are therefore homogeneous in the respective protected sets, under the same characteristic uniqueness hypotheses as N-275. At all three cuts the signed triton flux vanishes by reversal symmetry. This statement concerns flux *integrated in momentum*, and allows ordinary counter-propagating particles. The material is closed to net tritium.

Let \(N_H=n_0V_H\), \(\beta_C=V_C/V_H\), and let \(\beta=V_o/V_H\) denote the volume of the entire exterior relative to the hot volume, as in N-414. Thus \(\beta\ge\beta_C\). Round-torus volumes on these cuts are proportional to squared minor radius. In particular
\[
 \beta_C=(0.9999995^2-0.6600005^2)/0.66^2>1.2956,\qquad
 \frac{N_{T,{\rm exceptional}}(0)}{N_H}
 \le150.5\,\frac{0.6600005^2-0.66^2+1.0000001^2-0.9999995^2}{0.66^2}
 <0.000643 .
\]
Integrating the tritium continuity equation over the union of the two exceptional regions bounds all their births by their initial tritium plus actual additions and net inward signed tritium flux. This bound allows arbitrary later densities, temperatures and reaction histories there. For the closed three-cut construction the additions and net flux vanish; more generally the same argument allows a measured total exceptional inventory and net supply of at most \(0.001N_H\), leaving the protected calculations intact. Thus the full exterior birth count per hot pair satisfies \(y\le10^{-9}\beta_C+0.001\le10^{-9}\beta+0.001\).

To apply this last count, impose N-414's separate actual equal endpoint pressure, use its measured whole-device startup including this buffer, and take zero spare field or incoming energy. An absorbed gain of at least \(q\) requires
\[
 q[90+\beta(84+3013b_h)]-17589b_h
       \le (17589+3562q)y
\]
in keV per initial hot pair. The nominal core has \(0\le b_h\le0.024942126161\). At \(q=1.583\), substituting \(y\le10^{-9}\beta+0.001\) into the right side gives a positive gap even at \(\beta=1.27\) and maximum \(b_h\), greater than 0.49 keV. The coefficient of any additional \(\beta\) is positive. Hence this fuel-rich staged preparation cannot attain gain 1.583 under those energy-account hypotheses. This test is conditional on the existence of the indicated history; a kinetic failure of pressure matching would already violate another requirement. [Whole-device gain inequality](shaped-wall-exterior-burn-budget.md)

**Other spatial preparations.** A nonuniform rate makes the temporal mixture weights depend on the characteristic momentum. A local sufficient replacement is to measure \(n_D,n_T\le n_f\) and unshifted Jüttner gains with \(\theta\le\theta_c=0.201\) throughout the emitter's backward cone, retaining the original old cold/fast support there, with specular transport and \(E=0\). For \(K\ge0.31\) keV, \(\theta^{-3/2}e^{-K/\theta}\) increases on \(0<\theta\le\theta_c\). The Gaussian partition lower bound then supplies a single radial upper envelope for every local thermal source on the eligible high part. The unrefreshed launch is absent on \(0.31\le K\le200\). Flight-integrated gain weights are at most one on each history. Integrating this fixed envelope with the same Gaussian calculation gives at most \(35n_f\); the low part costs at most \(e^{4.5(0.31)}n_f<5n_f\) by the measured count. The rate argument with \(40n_f\) in each parent gives **less than \(5.68\times10^{10}\) births/m³** through the gate. Neither the energy bootstrap nor zero tilt has been inferred for a nonuniform gas from its wall pressure.

Alternatively, on a physical domain of dependence where each actual parent differs in total-variation norm from the N-380 reacting reference by at most \(\delta n_f\), the integrated birth error per unit volume is bounded by \(1.5(1.8\times10^{-21})n_f^2(2\delta+\delta^2)\), by bilinearity of the bounded microscopic kernel. For \(\delta\le10^{-8}\) this is below \(6.12\times10^{-5}n_0\). N-380's radial-envelope comparison for fixed angular degree and finite integrated rate can make this error arbitrarily small on its protected cold domains at sufficiently large shell momentum and dilation. Incoming hot parents, nonzero tilt, tritium fueling, or broad unprotected transitions in other designs require their actual bounds in the local or inventory estimates. [Reflected source comparison](shaped-wall-reacting-weak-wall-refill.md) · [Spatial rate hypotheses](shaped-wall-spatial-collar.md) · [Lean verification](../../PlasmaLean/Design/ColdFuelYield.lean)
