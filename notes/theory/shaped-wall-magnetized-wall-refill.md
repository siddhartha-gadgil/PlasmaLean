# A submicrometre gas layer tests collisional wall power on the original guide

| Field | Value |
|---|---|
| ID | N-365 |
| Kind | Finite-gate collision test using the measured moments of magnetized gas close to the material |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 original harmonic guide, N-275 energy-matched relaxation, N-285 operating point, N-288 pressure floor, N-290 and N-293 electron packing, N-359 positive source transport, N-362 magnetic reflected trajectories |
| Requires | A sufficiently weak member of the original 5 T family at fixed minor length at least 1 mm, a neutral D/T/e exterior gas, and the stated bounds on raw kinetic pressure per electron and total momentum in a gas layer of thickness 0.83 micrometres. |
| Produces | In the stated closed relaxation model, electrons below 0.32 eV alone exclude the 600 W/m² cap even for a mean over the full 1.5 s gate. The material population and its angular or energy distribution at launch can be arbitrary. |
| Status | The source moment comparison and application of the orbit bounds to the physical wall are analytic arguments. Algebraic, integral and numerical implications are identified in the accompanying Lean module. |
| Last updated | 11 December 2026 |

Here the cold gas need not have a prescribed electron temperature, a Maxwellian electron population, or a known density. A common part of its *collision source* is enough. The relevant slow electrons in the original shaped magnetic field spend the required preceding time within **0.83 µm of the material**, even when there are many reflections. Angular concentration of the pre-existing pressure carriers elsewhere in momentum space has no effect on this positive flux. [Characteristic source formula](shaped-wall-collisional-wall-refill.md) · [Actual-wall orbit bounds](shaped-wall-characteristic-aperture.md)

## Measurements and model

Use physical seconds and a 1.5 s discharge. In that exterior gas layer assume the following throughout each backward segment being counted.

* The field is the original static harmonic guide, the electric field is zero and the material is specular. D, T and electrons obey the N-275 laboratory-frame, common-rate, energy- and momentum-conserving BGK relaxation with \(\nu\ge1\ {\rm s}^{-1}\). The electron equation has no fusion removal. Additional species in the layer require their own number, mass and energy account. Fuel can react elsewhere. An ash-free exterior is automatic for some causally separated preparations, and is a hypothesis for a general participating plasma.
* Write \(n=n_e=n_D+n_T\), let \(p\) be the total raw pressure (one third of the sum of the kinetic stress traces), and let \(e_0=1.602176634\times10^{-19}\) J/eV. Require \(p\ge429000\) Pa and \(p\le 2n(100e_0)\). Static scalar force balance on the connected original guide together with the core supplies the first inequality. Local 100 eV raw pressure-per-particle bounds on each species suffice for the second. Only this summed inequality is used. A thermometer on the mathematical boundary alone need not give the same bound through 0.83 µm of gas.
* If \(\rho\) is the sum of lab-frame rest-mass densities and \(g\) the total mechanical momentum per volume, assume \(|g|\le \rho(50\,{\rm m/s})\) in the layer. Equal oppositely directed beams can have \(g=0\). The bound concerns net momentum, with no smallness requirement on the stress anisotropy or on the individual particle speeds. Maintain the positive semiclassical electron phase density ceiling \(2/h^3\).

The evidence needed from a candidate is a layer's raw mean energy, number and momentum information and a specified collision evolution. The slow electrons used below can be absent initially. [Closed kinetic collision model](shaped-wall-causal-burn.md) · [Finite-pulse pressure readout](shaped-wall-burn-equilibrium-distance.md)

## An electron source common to all admissible local distributions

First consider \(g=0\). Write \(\theta\) for the energy temperature of the normalized common BGK gain, expressed numerically in eV. The target is radial in this case. Let \(U\) be the initial or instantaneous kinetic energy density to be matched. At every positive-energy plasma state \(3p/2\le U\le3p\). The Jüttner targets have summed pressure \(2n\theta e_0\), hence \(U\ge3n\theta e_0\). Thus \(\theta\le200\). The N-290 electron occupation dual at 165 km/s gives
\[
 n\le 4.0\,10^{25}+1.22\,10^{20}p.
\]
This uses only electron kinetic moments bounded by the total positive scalar trace and holds in the gas just as at the material. Consequently \(p/(ne_0)>0.02899\) eV, because \(p/(4.0\,10^{25}+1.22\,10^{20}p)\) increases with \(p\). The summed edge bound also gives \(n>1.33\,10^{22}\ {\rm m^{-3}}\). No upper pressure bound is needed. [Occupation inequality and explicit density trial](shaped-wall-wall-pressure-field-budget.md)

For one radial Maxwell–Jüttner law of energy temperature \(\vartheta\) and rest energy \(mc^2\), put \(y=\vartheta/(mc^2)\). Its mean kinetic energy is at most
\[
 \vartheta[3/2+(75/16)y+(105/32)y^2].
\]
To see this, write \(s=K/\vartheta\). The number normalization divided by its nonrelativistic counterpart is the gamma-\(3/2\) expectation of \((1+ys)\sqrt{1+ys/2}\), with unit scale. Its denominator is at least one. For the mean energy bound use \((1+ys)(1+ys/4)\) times \(s\) in the numerator. For the electron and both heavier ions up to 201 eV this is below \(1.503\vartheta\). The corresponding upper bound on the partition function is its nonrelativistic value times \(1+15y/8+15y^2/16\). [Electronic flux and partition estimates](shaped-wall-angular-budget.md)

The same numerical range of source parameters holds for the allowed nonzero momentum. In the common target write \(w\) for the velocity corresponding to its natural tilt, \(\Gamma=(1-|w|^2/c^2)^{-1/2}\), and \(\theta\) for the temperature in its exponent \(-(K-w\cdot p_{\rm mom})/(\theta e_0)\). Its proper temperature is \(\Gamma\theta\); proper particle counts are lab counts divided by \(\Gamma\). Its proper pressure is exactly \(p_*=2n\theta e_0\). The target four-momentum identity, following by a boost of the radial kinetic tensor, gives \(|g|=(\mathcal E_*+p_*)\Gamma^2|w|/c^2\ge\rho\Gamma |w|\), hence \(|w|\le50\) m/s. The common model matches the lab kinetic energy and momentum themselves. Writing \(U_*\) for the proper kinetic energy density, its matched lab energy is
\[
 U=\rho c^2(\Gamma-1)+\Gamma^2 U_*+(\Gamma^2-1)p_* .
\]
Again \(U\ge3n\theta e_0\), and \(\Gamma\theta<201\) eV. Since \(\Gamma<1+10^{-12}\), \(\rho/n<5.011\,10^{-27}\) kg and \(c^2(\Gamma-1)\le|w|^2\) in this speed range, it follows that
\[
 U/(ne_0)\le 3.007\theta+0.000079,\qquad
 \theta>0.0143,\qquad n\theta>1.33\,10^{24}\ {\rm eV\,m^{-3}} .
\]
For the product bound use \(\frac32p/(ne_0)\le U/(ne_0)\), \(p/(ne_0)>0.02899\), and \(p\ge429000\). [Kinetic boosts, current and stress](shaped-wall-drifting-thermal-wall.md)

For a stationary radial gain the unnormalized amplitude on \(K\le0.32\) eV in units of the constant density \(1.33\,10^{22}/(2\pi m_e\,200e_0)^{3/2}\) is
\[
 \frac{n}{1.33\,10^{22}}(200/\theta)^{3/2}\exp(-0.32/\theta).
\]
Writing \(y=1/\theta\), use \(n\ge1.33\,10^{22}\) for \(1/200\le y\le1\). The resulting lower bound is increasing there. For \(1\le y\le70\), use \(n\ge1.33\,10^{24} y\). The resulting bound is proportional to \(y^{5/2}\exp(-0.32y)\), which has a single maximum and takes its minimum at one of the endpoints. Endpoint substitution and the partition correction give the lower amplitude factor 0.995. This comparison links low-temperature normalization to the number forced by pressure. Independently minimizing the number and temperature would lose most of the flux.

The physical gain retains at least 0.99 times that radial floor at the allowed tilt. Indeed \(Z_{\theta,w}=\Gamma\exp[m_ec^2(1-1/\Gamma)/(\theta e_0)] Z_{\Gamma\theta,0}\) by the mass-shell Jacobian and cancellation of odd proper tangential momentum. On the selected energy ball \(|p_{\rm mom}|<3.06\,10^{-25}\) kg m/s, so \( |w||p_{\rm mom}|/e_0<0.000096\) eV. In the exponent the additional rest-energy factor costs less than \(0.000000015\) eV using \(m_e|w|^2\). Dividing by \(\theta>0.0143\) and using \(e^{-x}\ge1-x\) leaves more than 0.993. The extra normalization factors from \(\Gamma\) are within the stated 0.99 allowance, using the same radial partition upper bound at \(\Gamma\theta\). This also applies when \(w\) points toward the gas in the interior of the layer.

For a constant lower phase density \(f_0\) on the selected ball the lower one-way incident kinetic power at a material point is
\[
 \pi f_0\int_0^{K_{\max}}K(2m_e K+K^2/c^2)\,dK .
\]
Here the hemisphere integral of the incoming cosine equals \(\pi\), and \(v\,d|p_{\rm mom}|=dK\). The conservative unshifted flux floor at 0.32 eV is \(1360\ {\rm W/m^2}\). At 0.30 eV it is \(1100\ {\rm W/m^2}\). The shifted lower bounds are 0.99 times these values. These powers refer to a *unit regenerated fraction* of the common gain on the measured momentum ball only.

## Why one micrometre of gas suffices

Fix \(\ell\ge1\) mm and one second of lookback. Each selected electron has \(|p_{\rm mom}|/(eB_0)<0.382\,\mu{\rm m}\) using \(B_0=5\) T for the reference axial field. Use N-362's meridional canonical quantity \(I=r^2/2-\det(s,p_m)/(qB_0)\) in physical length units. Its endpoint error, including every specular return, tends uniformly to zero for the bounded electron momentum shell on sufficiently weak N-220 members. For an orbit ending at any wall radius \(r_W\), any earlier radius \(r\) within that second satisfies
\[
 r_W-r\le2\frac{|p_{\rm mom}|}{eB_0}+
              \frac{2|\Delta I|}{r_W+r}.
\]
The endpoint determinants are bounded by \((r_W+r)|p_{\rm mom}|\). The estimate remains valid at tiny incidence angles and for non-radial wall normals. For example take \(r_W>0.99\ell\), \(\max(r_W)-\min(r_W)<0.03\,\mu{\rm m}\) on the material and \(|\Delta I|<\ell(0.012\,\mu{\rm m})\) on the measured shell. All three follow for sufficiently weak shaping at fixed \(\ell\); N-362 gives inequalities with which to verify a finite engineered member. At the earlier location the radial distance to the wall on the same section ray is bounded by \(r_W-r+\max(r_W)-\min(r_W)<0.83\,\mu{\rm m}\). Euclidean distance is at most this radial distance. This argument permits the particle to travel a large tangential distance and uses no approximation of its normal displacement by the free-streaming speed times the pulse duration. [Finite-time canonical excursion on the actual vessel](shaped-wall-characteristic-aperture.md)

At time \(t\) count the most recent \(\min(t,1\,{\rm s})\). The preceding orbit remains in the measured gas throughout this segment for flux-almost-every reflected history. Electron energy is conserved on flights and reflections, so the lower phase density on this shell survives integration of the positive source. The regenerated weight is at least \(1-\exp[-\min(t,1)]\) at one inverse second. Its mean over the specified 1.5 s gate is \((1+e^{-1})/3>0.455\). Even with the allowed tilt, the whole-wall, whole-time mean incidence exceeds **610 W/m²**. A pointwise or instantaneous cap also fails; for instance, the smaller 0.30 eV shell already gives more than 680 W/m² at one second. The argument counts no contributions from faster particles or from the unrefreshed initial state.

These estimates are conditional on the common-rate collision law, the gas-side column and the small total momentum there. A collisionless preparation or a very thin, rapidly moving, nonneutral or ash-bearing edge requires its own estimate. The smallness threshold in actual N-220 shaping has not been evaluated. [Lean source and flux bounds](../../PlasmaLean/Design/MagnetizedWallRefill.lean)
