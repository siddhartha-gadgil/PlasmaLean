# Hot deuterons striking cold tritons exclude the mixed launch

| Field | Value |
| --- | --- |
| ID | N-382 |
| Kind | Microscopic reaction and ignition force-balance obstruction |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-256 accepted microscopic D–T response and thermal comparison, N-258 product kinematics, N-369 material reservoirs, N-379 initial data, N-380 charged energy matching, N-381 weak Maxwell stress test |
| Requires | The actual convex interpolation, N-256 incident-product collision law, one nonnegative common conservative laboratory BGK rate, and the all-charged material-frame kinetic trace. A pulse exclusion uses the local initial traces specified below. |
| Produces | A pressure-rate gap on a broad interval of mixture fractions, a bound on the permissible product of hot and cold fuel densities, and a second test independent of the daughter angular law |
| Difficulty | The incident pair is cross-temperature, with a very dense cold population. The output estimate must use the accepted microscopic response and the born alpha on the same event. |
| Status | Complete mathematical argument below. The kernel panel bound uses outward rational arithmetic; Lean checks the population, source, rate and density-product estimates. |
| Lean evidence | [MixedFuelIgnition.lean](../../PlasmaLean/Design/MixedFuelIgnition.lean) |
| Last updated | 11 December 2026 |

**Switching off relaxation does not restore force balance for the N-379 launch once its D–T channel is active.** At points where the cold mixture fraction is between 49% and 51%, hot deuterons striking cold tritons alone raise the scalar pressure by more than **1.94478 MPa/s** at ignition. The 15 keV core rises by less than **0.315102 MPa/s**. The comparison uses interior volumes, so the wall trace can be weak. It applies to every sufficiently large finite shell momentum at any of the admitted physical sizes. [Actual N-379 interpolation](shaped-wall-weak-angular-pulse.md) · [N-381 initial Maxwell stress test](shaped-wall-initial-pressure-split.md)

## Which populations collide

Put \(n_0=5\times10^{19}\,\mathrm{m}^{-3}\) and \(j_k=1.602176634\times10^{-16}\) J/keV. The hot mixture weight is \(1-\chi\), and the outer material weight is \(\chi\). Both full reservoirs have total scalar kinetic pressure \(p_*=480652.9902\) Pa. At the 15 keV hot endpoint the D and T counts are each \(n_0\) and the electron count is \(2n_0\). At the outer endpoint \(n_e=n_*=1.505\times10^{22}\,\mathrm{m}^{-3}\) and \(n_T=n_D=n_*/2=150.5n_0\). Each cold species splits into its full-number smooth, nearly filled radial ball with weight \(1-\eta\) and its rare pressure-bearing shell with weight \(\eta=\eta_M\). Take the N-380 large-momentum range \(M\ge1000m_Tc\) and \(\eta<0.01\); both hold eventually along either N-379 large-momentum sequence. The material angular degree and the shell orientation are free in this calculation, provided their normalizations, initial reversal symmetry and the stated scalar energy bounds hold. Define

\[
 x=n_{D,\mathrm{hot}}/n_0=1-\chi,\qquad
 y=n_{T,\mathrm{cold\ ball}}/n_0=150.5(1-\eta)\chi.
\]

This one term of the binary product yields a lower bound on the **event count**. The estimate below on the signed net half-trace per event, which holds for every accepted incident pair, is what allows the other event populations to be discarded when bounding pressure. Set \(q_s=\mathbf p\cdot v_s/2\) and \(p=\frac23\sum_s\int q_s f_s\,d^3p\), including newly born charged ash. [Actual accepted law](shaped-wall-collisional-thermal-burn.md) · [Kinematic bounds](shaped-wall-coupled-collisional-burn.md) · [Cold spectrum and energy ledger](shaped-wall-reacting-weak-wall-refill.md)

## A lower reactivity uniform over slow target directions

Write \(u_s=\mathbf p_s/m_s\), a momentum coordinate rather than relativistic velocity. For the full-number radial triton ball the bound on all ball pressures is \(p_c<0.46\) Pa. At \(|u_T|\ge10000\,\mathrm{m/s}\) the increasing function \(\mathbf p\cdot v=m_T |u_T|^2/\sqrt{1+|u_T|^2/c^2}\) exceeds \(4.99\times10^{-19}\) J. The fraction of cold tritons outside that speed set is therefore at most \(3(0.46)/[(7.525\times10^{21})(4.99\times10^{-19})]<0.001\). This argument tolerates any radial smoothing with the same full-number pressure bound.

Fix any one triton in the complementary slow set and integrate hot deuteron momenta with \(20\le z=|\mathbf p_D|^2/(2m_D)\le125\) keV. Then \(|u_D|>1.38\times10^6\,\mathrm{m/s}\) and \(0.992\le|u_D-u_T|/|u_D|\le1.008\), regardless of direction. The physical nuclear masses satisfy \(0.598<m_T/(m_D+m_T)<0.602\). Thus the classical relative energy \(E=\mu|u_D-u_T|^2/2\) lies between \(0.58z\) and \(0.62z\), where \(\mu=m_Dm_T/(m_D+m_T)\). Both incident energies are below the 199 keV full-acceptance cutoff. The N-256 enclosure \(0.996E\le E_{\rm CM}\le1.004E\) remains inside the 9–81 keV unit-acceptance interval, and its lower Møller speed bound applies. [Rate, units and relative-energy bounds](shaped-wall-collisional-thermal-burn.md)

The true normalized deuteron Jüttner momentum law dominates its 15 keV Gaussian divided by 1.00002. On a unit \(z\)-panel \([k,k+1]\) its mass is therefore at least \(1.128\sqrt{k/15}\,\exp[-(k+1)/15]/(15\cdot1.00002)\). Use N-256's outward bounds on square roots, exponentials, and the microscopic clipped response \(\min(10,\sigma v_{\rm M}/10^{-22})\). Take the smallest response bound among the eighth-keV relative-energy panels that cover the entire possible interval \([0.58k,0.62(k+1)]\). This covers every direction and retains the chosen incident population before any averaging. The following is standalone replay code from the existing [N-256 computations directory](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/collisional_thermal_burn.py).

```python
from fractions import Fraction as Q
from math import ceil, floor
from collisional_thermal_burn import exp_minus_lower, floor_at, response_lower, sqrt_floor

lower = Q(0)
panels = {
    i: response_lower(Q(i, 8), Q(i + 1, 8))
    for i in range(floor(8 * Q('.58') * 20), ceil(8 * Q('.62') * 125))
}
for k in range(20, 125):
    first = floor(8 * Q('.58') * k)
    stop = ceil(8 * Q('.62') * (k + 1))
    rate = min(panels[i] for i in range(first, stop))
    mass = (Q('1.128') * sqrt_floor(Q(k, 15), 10**6)
            * exp_minus_lower(Q(k + 1, 15)) / (15 * Q('1.00002')))
    lower += floor_at(rate * mass, 10**8)
assert lower == Q('0.65062897')
```

After averaging over the actual cold tritons, the whole cross coefficient exceeds \(0.999\cdot0.6506>0.649\), in units of \(10^{-22}\,\mathrm{m^3/s}\). The conditional bound uses a Jüttner law for the hot deuterons only. An equal-temperature reactivity table would describe a different pair. The nuclear cross section here is the specified Bosch–Hale fit with N-256's cutoffs. [Bosch and Hale, cross-section parametrization](https://doi.org/10.1088/0029-5515/32/4/I07)

## The pressure-rate comparison

Under the prescribed conditionally isotropic CM emission, every accepted incoming pair gives \(\mathbb E[K_\alpha\mid\mathrm{pair}]>3420\) keV. On every sampled daughter \(K_\alpha-q_\alpha<6.1\) keV, while the two parents' removed \(q_D+q_T\) is less than 400 keV. Therefore every accepted pair contributes a mean increment in total charged half-trace exceeding **3013.9 keV**. In particular all other accepted pairs have nonnegative contributions. The test component alone gives at any interior point

\[
 S_{\rm reaction}\ >\ \tfrac23 j_k n_0^2\,10^{-22}(3013.9)(0.649)xy
 \ \ge\ 80480(0.649)xy\quad\mathrm{Pa/s}\qquad(xy>0).
\]

At the pure 15 keV core the common BGK target equals the launch law. The N-256 upper quadrature on the actual accepted hot pair gives \(\langle\sigma v_{\rm M}\rangle\le2.871108\times10^{-22}\,\mathrm{m^3/s}\). Bounding \(q_\alpha\le K_\alpha\) and using its conditional mean below 4110 keV yields

\[
 S_{\rm core} < \tfrac23 j_k n_0^2(2.871108\times10^{-22})(4110)
               <315102\ \mathrm{Pa/s}.
\]

It remains to check that changing the relaxation frequency cannot remove the mixed excess. Let \(N_\chi=(1-\chi)2\times10^{20}+\chi\,3.01\times10^{22}\) be the total charged particle density, \(U_\chi\) the initial charged kinetic energy density and \(p_G=N_\chi j_k\Theta\) the scalar pressure of the matched BGK gains. Reversal symmetry gives zero total momentum and a common zero-boost Jüttner target. On \(0.05\le\chi\le0.95\), \(N_\chi\ge1.695\times10^{21}\,\mathrm{m}^{-3}\). The per-particle inequality \(K\le\mathbf p\cdot v\) gives \(U_\chi\le3p_*\), and the matched mean energy inequality \(\bar u_s\ge1.5\Theta\) gives \(0<\Theta<3.55\) keV. N-258's upper comparison at all these temperatures, using rest energies \(m_sc^2>510\) keV, gives

\[
 \bar u_s(\Theta)\le1.5\Theta+\frac{15\Theta^2}{8m_sc^2-6\Theta}<1.514\Theta.
\]

At the hot endpoint \(U_h\ge1.5p_*\). At the cold endpoint the rare shell carries more than \(p_*-0.46\) Pa and \(K/(\mathbf p\cdot v)\ge1000/1001\) there, so \(U_c>2.996p_*\). Energy is linear in the initial mixture, hence \(1.514p_G\ge U_\chi\ge[1.5(1-\chi)+2.996\chi]p_*\). In the tested interval **\(p_G>1.04p_*\)**. Consequently any common nonnegative finite BGK frequency \(\nu\) gives scalar production \(\nu(p_G-p_*)\ge0\), including a fully disabled relaxation. The rate can vary with location, provided the initial source has the trace needed for the pressure derivative. [Conservative BGK matching and Jüttner energy inequality](shaped-wall-coupled-collisional-burn.md)

| Region | All-charged initial pressure rate | Gap above the pure hot-core upper bound |
| --- | ---: | ---: |
| \(0.05\le\chi\le0.95\) | \(>369650\) Pa/s | \(>54548\) Pa/s |
| \(0.49\le\chi\le0.51\) | \(>1944780\) Pa/s | \(>1629678\) Pa/s |

If the daughter direction is arbitrary for each pair, the existing kinematics still gives \(1400<K_\alpha<6700\) keV for every event. In that case the net charged half-trace exceeds 993.9 keV. The midpoint interval then has scalar production **above 641330 Pa/s**, while the hot core is **below 513670 Pa/s**. This directionwise variant uses the raw charged pressure in the material frame, so it covers a directionally biased newborn population without a separate subtraction of its bulk flow. The source can transfer charged momentum to a neutron. The binary energy, incident rate and target frequency hypotheses are otherwise the same. [Alpha and neutron kinematics](shaped-wall-coupled-collisional-burn.md)

## Interior force test and alternative loadings

The spatial kinetic flux of the raw trace vanishes initially everywhere because the distribution is even under complete momentum reversal at each position. The magnetic rotation of that trace is zero, and the initial electric field is zero. Thus the local pressure rates above enter the weak pressure equation at launch. By continuity of the actual cutoff and the existence of the two open pure plateaus, there is an interior open ball with \(0.49<\chi<0.51\). Take compactly supported smooth unit bumps in that ball and in the hot plateau. A compact gas path \(\gamma\) joining their centers, and a sufficiently small common radial bump \(\zeta\), give a smooth displacement \(\int_0^1\gamma'(s)\zeta(x-\gamma(s))ds\) with divergence equal to the difference of the endpoint bumps. Changing its sign selects the positive mixture-minus-core pressure work.

Under N-381's interior kinetic source and moment traces, the normalized pressure-work difference therefore exceeds \(1.629678\times10^6 t+o(t)\) Pa at time \(t\) in seconds, for conditionally isotropic emission. The N-381 Maxwell argument uses \(E_0=0,B_0=H\) and controlled local field stress. For example on the backward cone of the displacement, locally square-integrable plasma current and the finite-energy Maxwell evolution give \(\|E(t),B(t)-H\|_2=o(\sqrt{t})\). Faraday tested against a fixed smooth field makes the linear magnetic cross term \(o(t)\), and the squared field difference is \(o(t)\) as well. This compares the actual magnetic stress without differentiating a square of a distribution. In that solution class there are no successive static scalar-MHD snapshots approaching ignition. No regularity at wall grazing is needed. This argument tests the stated static C4 pressure and magnetic stress on a reacting history. A pressure restricted to thermalized ash, a different kinetic source or a model with an additional stress requires its own balance. [Scope and weak-launch conditions](shaped-wall-initial-pressure-split.md)

More generally, if the same core is retained, the cross components have the tested spectra, and all other production at the comparison point is nonnegative, equal initial pressure rates require

\[
 \frac{n_{D,\rm hot}}{n_0}\,\frac{n_{T,\rm cold\ ball}}{n_0}
 <\frac{315102}{80480(0.649)}<6.034.
\]

For example with hot D held at \(0.5n_0\), that bound permits fewer than \(12.068n_0\) cold-ball tritons. N-379 instead has more than \(74n_0\) at equal mixing. This is a necessary density-product limit for that microscopic pair and source budget. It supplies no sufficient stability, wall-performance or gain criterion for a more separated loading.

The [Lean module](../../PlasmaLean/Design/MixedFuelIgnition.lean) verifies `slow_triton_fraction`, `relative_energy_panel`, `cross_response`, `hot_pressure_upper`, `normalized_cross_rate`, `mixture_product`, `mixed_slope_floors`, `product_ceiling`, `emission_direction_gap`, `target_temperature_upper`, `thermal_energy_factor` and `nonnegative_bgk`. The theorem `no_robust_mixed_pulse` applies the native common-witness finite-pulse contract: at any admissible operating point with the stated history slopes and interior equilibrium identity, the same equilibrium and transport history cannot satisfy robust design. The printed microscopic panel replay and the kinetic-to-Maxwell reduction are separate from these compiled comparisons.
