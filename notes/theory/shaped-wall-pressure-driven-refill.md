# Pressure tracking forces thermal electron incidence through a 16 mm material layer

| Field | Value |
|---|---|
| ID | N-411 |
| Kind | Finite-gate kinetic obstruction |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-258 reacting core, N-275 matched BGK, N-285 finite-pulse operating point, N-290 electron occupation, N-359 and N-362 reflected traces, N-386 homogeneous buffer, N-392 core pressure lower bound, N-404 full pressure tracking, N-409 energy defect |
| Requires | The nominal unit-rate protected core, a fuel-free neutral D/e buffer with fixed counts and energy density and zero matched momentum, and the corresponding target on the actual backward material histories. The pressure balance or the spatial rate comparison below must hold for those histories. |
| Produces | At least 949.63 J/m² of gross electron incidence in 1.5 s through the specified 16 mm layer when the scalar-pressure moment receives no net inward supply. The launch spectrum may have arbitrary angles. A closed 600 W/m² gate would require over 8328 Pa of integrated inward scalar-pressure supply under the same target and coverage conditions. |
| Status | Manuscript proof of the kinetic and physical trace comparisons. Lean verifies the target range, the interval and spectral integration, the numerical windows, the necessary supply and the full operating-point contradiction. |
| Last updated | 11 December 2026 |

An angularly concentrated buffer can send little energy toward the material at launch. To follow the subsequent rise in core pressure at fixed kinetic energy, however, it must generate pressure by relaxation or receive it through transport. The conservative collision law regenerates an electron distribution in all directions. Counting just the part generated during the last 16 mm of each incoming trajectory gives **949.63 J/m²** against the **900 J/m²** gross wall allowance over the nominal 1.5 s. This test uses elapsed time on the actual finite pulse and allows any nonnegative, integrable temporal relaxation schedule. [Full core tracking](shaped-wall-full-buffer-tracking.md) · [Finite-pulse test in Lean](../../PlasmaLean/Design/PressureDrivenRefill.lean)

## The buffer pressure balance

Write \(T=1.5\ {\rm s}\), \(h(t)\) for the nominal hot-core scalar pressure and \(h(0)=p_*=480652.9902\ {\rm Pa}\). In the monitored fuel-free buffer require equal, fixed D and electron counts \(n\) per unit volume, fixed total kinetic-energy density \(U\), zero matched momentum, \(E=0\), elastic specular material, and the N-275 common-rate laboratory-frame BGK operator. Its target \(G_s=n M_{s,\theta,0}\) is fixed and radial, where \(\theta\) has units of joules and \(P=2n\theta\) is the target's summed scalar pressure. Positivity of both distributions and \(3w_s/2\le K_s\le3w_s\), with \(w_s=\boldsymbol p\cdot\boldsymbol v_s/3\), imply
\[
 p_*/2\le P\le 2p_*.
\]
These predicates concern moments. They impose no restriction on the initial angular distribution or on its later unrefreshed part. The pressure tracked here is the raw scalar moment required by the candidate's constant-pressure condition on the prescribed harmonic guide. Matching a single normal stress or solving a different tensor equilibrium would change that condition. [Collision law](shaped-wall-causal-burn.md) · [Two-distribution mass-shell bounds](shaped-wall-buffer-energy-defect.md)

Define the scalar-pressure flux \(\boldsymbol F_p=\sum_s\int w_s\boldsymbol v_s f_s\,d^3p\). Taking this moment of the kinetic equation gives \(\partial_t p+\operatorname{div}\boldsymbol F_p=\nu(P-p)\). The magnetic rotation preserves \(w_s\). Suppose first that the same temporal rate \(\nu(t)\) applies on the monitored control volume \(V\) and along the material flights used below. If its volume mean pressure tracks \(h\), integration gives
\[
 h'=\nu(P-h)-J,\qquad J(t)=|V|^{-1}\int_{\partial V}\boldsymbol F_p\cdot n_V\,dA .
\]
An elastic specular face contributes zero to \(J\) by reflection. A spatially homogeneous third moment also has zero net flux through a closed control surface, even at arbitrary stress anisotropy. An interior cut into another plasma can import this moment. Measure it with its sign. Zero charge current by itself does not establish a zero third-moment flux. Let \(i(t)=[-J(t)]_+\), \(I(t)=\int_0^t i(u)\,du\), \(C=I(T)\) in Pa and \(g=h-I\). The comparison also holds with any integrable nonnegative upper envelope on the inward supply.

For \(s<t\), put \(A(s,t)=\int_s^t\nu(u)\,du\) and \(a=1-e^{-A(s,t)}\). The integrating factor in the pressure equation bounds the accumulated import by \(I(t)-I(s)\), because its attenuation factor is at most one. Since \(h(s)\ge p_*\ge P/2\) throughout the gate, this yields
\[
 g(t)-g(s)\ \le\ a[P-h(s)]\ \le\ aP/2. \tag{1}
\]
The full-gate lower bound \(h(s)\ge p_*\) follows from N-404. When \(i=0\) and the same target applies along histories back to launch, the positive electron gain has scalar pressure at least \(h(t)-p_*\) there, since its full radial pressure is \(aP/2\). For the material test, only a much shorter lookback is needed. [Nominal pressure monotonicity](shaped-wall-full-buffer-tracking.md)

There is a separate spatial version. Suppose the local scalar pressure equals the same absolutely continuous \(h(t)\) and \(-\operatorname{div}\boldsymbol F_p(t,x)\le i(t)\) throughout the tested histories. The fixed \(P\) and target must apply there. For almost every counted reflected path \(x(u)\), require the pointwise moment inequality \(h'(u)\le\nu(u,x(u))[P-h(u)]+i(u)\) for almost every path time. It follows, for example, from a classical local moment balance with a common pointwise-in-time bound on that divergence. For weaker solutions a valid transfer of the local representative to flux-almost-every path is required. Integrating with **that moving path's own** clock gives (1) with \(A=\int_s^t\nu(u,x(u))\,du\). This version permits spatially discontinuous rates whenever the stated pathwise inequality and integrability hold. A volume average of the divergence alone supplies the common temporal result. A bound on the integrated rate measured at fixed positions supplies neither the moving-path rate nor its correlation with the local pressure. [Spatial comparison and its original hypotheses](shaped-wall-spatial-collar.md)

## Count the thermal gain on actual impacts

Choose a material patch of positive area. Require the same matched electron target \(G_e\) on the gas paths of arclength up to \(L\) traced back from this patch during the gate. Having this target throughout the interior Euclidean \(L\)-neighborhood of the patch suffices. The electron has no fusion removal. On the prescribed magnetic guide and at elastic reflections its speed \(v\) and energy \(K\) are constant. For each incoming regular trace at time \(t\ge d=L/v\), discard all contributions before \(t-d\). Positivity in the characteristic formula gives
\[
 f_e(t,y,\boldsymbol p)\ge G_e(\boldsymbol p)\big[1-e^{-A(t-d,t)}\big].
\]
The entire backward path lies within distance \(L\) of its endpoint, even after intervening reflections. Require the usual mild Duhamel formula for incoming flux-almost-every history, including those reflections. This argument uses gross kinetic incidence. Each physical arrival contributes its incoming energy, including when the same electron encountered the material on a prior flight. No credit is taken for energy returned on reflection. No first-hit lower bound for distinct electrons is needed for this readout. N-365 used a prescribed collision floor on a submicrometre orbit family. Here (1) extracts the size of the collision contribution from the required pressure rise. [Positive transport formula](shaped-wall-collisional-wall-refill.md) · [Reflected material trajectories](shaped-wall-characteristic-aperture.md) · [Magnetized refill test](shaped-wall-magnetized-wall-refill.md)

Retain energies \(K\ge\theta/100\). The discarded target scalar pressure is at most \(n\theta/150\), since \(w_e\le 2K/3\). The whole electron target has pressure \(P/2=n\theta\), so
\[
 \int_{K\ge\theta/100}K G_e\,d^3p
 \ \ge\ \frac34\,\frac{149}{150}P. \tag{2}
\]
For the original \(n=1.505\times10^{22}\ {\rm m^{-3}}\) the flight window below is automatic. More generally N-290's physical electron occupation limit at launch gives \(n\le 4.0\times10^{25}+1.22\times10^{20}p_*<10^{26}\ {\rm m^{-3}}\), using the electron pressure bounded by the total \(p_*\). Against the lower target pressure \(P\ge p_*/2\) this gives \(K>0.000074\) eV on the selected radii. The relativistic electron mass shell then gives \(v>4000\ {\rm m/s}\), using \(m_ec^2<510999\) eV and \(c=299792458\ {\rm m/s}\). In particular \(d<4\,\mu{\rm s}\) at \(L=0.016\ {\rm m}\). This works without imposing either raw thermometer on the measured wall. If both 100 eV material thermometers identify this same D/e population carrying a late pressure above 637000 Pa, they require \(n>1.987\times10^{22}\ {\rm m^{-3}}\), already incompatible with the original count. Increasing \(n\) within the physical occupation limit does not remove (2) or the speed window. Without occupation, the same argument applies whenever the selected speeds meet the window; arbitrarily large classical counts at fixed pressure can drive the target temperature arbitrarily low. [Electron occupation bound](shaped-wall-fermion-wall-pressure.md) · [Nominal count thermometer](shaped-wall-full-buffer-tracking.md)

## The full-gate material budget

N-409 gives \(h(t)<480665\) Pa throughout the first \(4\,\mu{\rm s}\). N-392 bounds \(h(t)\) below by \((2/3)(5\times10^{19})(1.602176634\times10^{-16})(90+19.35t+0.4t^2)\) Pa. This exceeds **640000 Pa** throughout the final \(4\,\mu{\rm s}\). The initial and final averages therefore differ by at least \(159335-C\) Pa for \(g\). At each retained speed,
\[
 \int_d^T[g(t)-g(t-d)]\,dt
 =\int_{T-d}^Tg(t)\,dt-\int_0^d g(t)\,dt
 \ \ge\ (159335-C)d.
 \tag{3}
\]
Combine (1)–(3) and integrate the incident electron flux \(K v(\hat{\boldsymbol p}\cdot n)_+ f_e\) over momentum and physical time. The normalized angular mean of the positive directional cosine is \(1/4\); the characteristic lower bound (1) after time integration is uniform over endpoint directions, and each radius has \(v d=L\). For \(C\le159335\) Pa this proves the following bound on the fluence per unit area of the tested patch,
\[
 H_{\rm gross}\ \ge\ \frac38\frac{149}{150}(159335-C)L
 \quad {\rm J/m^2}. \tag{4}
\]
For larger \(C\) the same inequality is trivial by positivity. Area averaging uses the physical patch area as denominator on both sides. Its mean power is bounded by the actual contract's peak material power at each time. A facility using only a full-wall average and testing this on a fraction \(\eta\) of the wall must multiply the right-hand side by \(\eta\). The full-tube bound can be tightened using the actual flight-specific pressure averages and target spectrum. [Initial pressure bound](shaped-wall-buffer-energy-defect.md) · [Terminal pressure polynomial](shaped-wall-gyrophase-density.md)

At \(L=16\) mm and \(C=0\), (4) gives **949.6366 J/m²**, or **633.09 W/m²** on the 1.5 s gate. At fixed depth the 600 W/m² limit requires \(C>8328\) Pa. With negligible import, every covered depth above 15.164 mm up to 16 mm already fails. The same conclusion holds for a deeper measured buffer by restricting the lookback to the most recent 16 mm. This gives a concrete test of a proposed connecting region. A low-dose transition could have a thinner region of common target, an identifiable inward supply of the scalar-pressure moment, or spatially different target density, temperature or drift along incident histories. For a general shaped-wall preparation the pressure trace, that supply and the characteristic target must still be established in the same physical state. [Buffer-to-material transition](shaped-wall-buffer-transmission.md) · [Native interval, spectrum and finite-pulse bounds](../../PlasmaLean/Design/PressureDrivenRefill.lean)

The relativistic mixture literature gives explicit conservative relaxation operators with matched equilibria. The calculation above uses the particular laboratory operator specified in N-275. The boundary regularity literature treats the grazing set even in strictly convex domains; here regular incoming mild traces on the actual vessel are a stated hypothesis. [Hwang, Lee and Yun](https://arxiv.org/abs/2306.05349) · [Guo, Kim, Tonon and Trescases](https://arxiv.org/abs/1212.1694)
