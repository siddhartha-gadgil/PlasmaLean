# Pressure determines a common thermal electron source even when the gas changes

| Field | Value |
|---|---|
| ID | N-416 |
| Kind | Conditional finite-gate obstruction from positive kinetic transport |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-275 conservative laboratory BGK, N-285 nominal finite pulse, N-359 and N-362 reflected material traces, N-365 Jüttner moment bounds, N-392 and N-404 nominal core history, N-411 pressure and time-window test |
| Requires | The actual neutral D/e gas along the indicated backward paths, zero local matched momentum, the stated density interval and actual raw pressure, a purely magnetic guide, specular reflection, and a regular incoming kinetic trace. The two rate hypotheses below give separate tests. |
| Produces | Over 932 J/m² in 1.5 s through a 21 cm gas neighborhood at rate at least one per second, or over 938 J/m² through 1.9 m when local pressure tracking requires the refill. |
| Status | Analytic derivation of the matched source, physical path comparison and pressure-moment balance. Lean verifies the variable-temperature source bounds, spectral integral, gain, inward supply and contract inequalities. |
| Last updated | 11 December 2026 |

Gas with changing number density and temperature can still have a measurable part of its thermal electron source in common. On the specified 1.5 s pressure history that common part contains **over 11,850 J/m³** between 20 and 160 eV of quadratic electron momentum energy. At a relaxation rate of at least \(1\,{\rm s}^{-1}\), its continuously regenerated share exceeds the peak material limit after the first \(0.1\,\mu{\rm s}\) in a 21 cm layer. Independently, when pressure growth must come from relaxation, a 1.9 m layer exceeds the full 900 J/m² material allowance. Both conclusions allow anisotropic launch spectra and rate, count and temperature variation on the actual reflected paths. [Nominal hot history](shaped-wall-full-buffer-tracking.md) · [Native inequalities](../../PlasmaLean/Design/VariableTargetRefill.lean)

## One electron source present throughout the gas

Use the nominal unit-rate protected core, with raw pressure \(h(t)\) in Pa. N-404 gives \(480652<h(t)<955137\) on the gate. Consider a physical gas neighborhood of a positive-area material patch. Throughout the paths being tested let \(p=h(t)\) be the gas-side **raw scalar pressure**, with equal D and electron counts \(10^{22}\le n\le6\times10^{22}\ {\rm m^{-3}}\), zero tritium and ash, and zero total matched momentum. These are local conditions on the gas. An upper count inferred from N-396 at the material alone cannot be extended to the layer without a density observation or a transport argument. At fixed charged counts N-275's energy- and momentum-matched common BGK target has zero tilt, a shared temperature \(\theta\) in eV, and pressure \(P=2n\theta e_0\), with \(e_0=1.602176634\times10^{-19}\ {\rm J/eV}\). Write \(U=U(t,x)\) for the local charged kinetic-energy density, equal to the target kinetic-energy density. Both temperatures and counts can change between different points on one incoming history. [Specified collision model](shaped-wall-causal-burn.md) · [Wall count measurement](shaped-wall-wall-count-capacity.md)

For each massive particle, \(3w/2\le K\le3w\), where \(w=\boldsymbol p\cdot\boldsymbol v/3\). Thus \(1.5h\le U\le3h\) and \(1.5P\le U\le3P\), whence \(h/2\le P\le2h\). Also \(3n\theta e_0\le U\) gives \(\theta<600\) eV. For a radial Jüttner law with \(y=\theta/(mc^2\text{ in eV})\), its mean kinetic energy and number partition obey
\[
 u_s(\theta)\le \theta e_0[1.5+75y/16+105y^2/32],\qquad
 Z_s\le (2\pi m_s\theta e_0)^{3/2}[1+15y/8+15y^2/16].
\]
These follow by changing variables to \(K/(\theta e_0)\) in the radial integrals and bounding the square-root Jacobian by its tangent. At \(y<600/510000\), the two factors are below 1.506 and 1.003. Hence \(U\le3.012 n\theta e_0\), \(n\theta\ge1.48\times10^{24}\ {\rm eV\,m^{-3}}\) and \(24\le\theta<600\) eV. The lower product bound retains the relation between cold targets and their required density. [Jacobian and moment formulas](shaped-wall-magnetized-wall-refill.md)

Use quadratic momentum energy \(E=|\boldsymbol p|^2/(2m_e e_0)\) in eV and select \(20\le E\le160\). The actual kinetic energy obeys \(K\le E e_0\). Relative to the constant density \(G_0=10^{22}/(2\pi m_e\,600e_0)^{3/2}\), the electron target amplitude is bounded below by
\[
 \frac{s x^{3/2}e^{-4x/15}}{1.003},\qquad
 x=600/\theta\in[1,25],\quad s=n/10^{22}\ge\max(1,0.245x).
\]
The squared numerator is at least 0.57. On \(1\le x\le4\), \(x^3e^{-8x/15}\) increases. On \(4\le x\le25\), \(0.245^2x^5e^{-8x/15}\) has its sole internal turning point at \(75/8\), a maximum. Substituting the endpoints in these two bounds suffices. Consequently **every matched electron target contains \(G_*=0.75 G_0\,\mathbf1_{20\le E\le160}\)** in the usual \(d^3p\) measure. This is a source inequality; the old electron density at a given direction may vanish.

The mass shell gives \(\gamma=\sqrt{1+2E/(m_ec^2\text{ in eV})}<1.00032\), \(K/(Ee_0)=2/(\gamma+1)>0.9998\), and \(v=\sqrt{2Ee_0/m_e}/\gamma>2.6\times10^6\ {\rm m/s}\) on this shell. Its kinetic-energy density is bounded below by
\[
 W_*=\int K G_*\,d^3p\ \ge\
 0.75(0.9998)(10^{22})e_0
 \frac{4(160^{5/2}-20^{5/2})}{5\sqrt{\pi}\,600^{3/2}}
 \ >\ 11850\ {\rm J/m^3}.
\]
The \(4/5\) comes from integrating \(E^{3/2}\) against \(dE\) and the three-dimensional radial Jacobian. The calculation uses the nonrelativistic energy solely as a momentum coordinate throughout. [Kinetic moments and material incidence](shaped-wall-collisional-wall-refill.md)

## Twenty-one centimetres at a lower rate of one per second

At an actual electron impact at time \(t\) trace back for \(d=L/v\), taking \(t\ge d\). The electron travels arclength \(L\) in the actual guide \(E_{\rm field}=0,\ B=H\), including elastic specular reflections. Its speed and momentum radius stay fixed. If the above source conditions hold in the interior Euclidean \(L\)-neighborhood of the patch, they hold throughout each such segment, regardless of the flight's curvature. Use the incoming mild Duhamel formula on flux-almost-every reflected path with \(A=\int_{t-d}^t\nu(u,x(u))\,du\). All earlier history is nonnegative. The surviving gain from this segment is at least \(G_*(1-e^{-A})\) at the material. No derivatives of the target or upper bound on \(\nu\) enter. Whenever a weak gas solution supplies only a bulk density, this result still needs its physical incoming mild trace. [Reflected physical traces](shaped-wall-characteristic-aperture.md) · [Positive source formula in optical age](../../PlasmaLean/Design/CollisionalWallRefill.lean)

If \(\nu\ge1\ {\rm s}^{-1}\) on those segments, then \(A\ge d\) numerically in seconds and \(1-e^{-A}\ge0.999d\) for \(d\le10^{-6}\) s. At \(L=0.21\ {\rm m}\) every selected window has \(d<10^{-7}\ {\rm s}\). Integrating \(K v(\hat{\boldsymbol p}\cdot n)_+ f_e\) over the physical incoming momenta gives \(Q_e\ge0.999\,L\,W_*/4>621.50\ {\rm W/m^2}\) from \(0.1\,\mu{\rm s}\) to the end. The cosine mean on the unit sphere is \(1/4\), and \(vd=L\). The gate fluence exceeds **932.25 J/m²**. This rate test requires no information about inward pressure transport. Early impact windows alone suffice for the peak test.

## A spatial rate forced by the tracked pressure

For the second test allow any nonnegative, path-integrable rates. Define \(\boldsymbol F_p=\sum_s\int w_s\boldsymbol v_s f_s\,d^3p\). Its exact scalar-pressure moment balance on this fuel-free, purely magnetic region reads \(h'=\nu(P-h)-\operatorname{div}\boldsymbol F_p\). Suppose the local supply into this moment obeys \(-\operatorname{div}\boldsymbol F_p(t,x)\le i(t)\), with \(i\ge0\) integrable in Pa/s, on the flux-almost-every path used below for almost every path time. A classical local balance with this uniform bound suffices. An integral rate measured at fixed \(x\) alone does not determine the rate on a moving orbit. The conservative upper bound \(P\le2h\) gives \(h'\le\nu h+i\) there, including when the target changes along the orbit or when \(P<h\). This same argument works if only that last pathwise inequality has been measured.

Put \(I(t)=\int_0^t i\), \(C=I(1.5)\), \(g=h-I\). Multiplying by the integrating factor based at \(s=t-d\) gives \(e^{-A}h(t)\le h(s)+I(t)-I(s)\), and therefore
\[
 g(t)-g(s)\le955137(1-e^{-A}).
\]
For each selected radius \(d=L/v\). N-409 and N-411 give \(h<480665\) on the first \(4\,\mu{\rm s}\), and \(h>640000\) on the final \(4\,\mu{\rm s}\). At \(L=1.9\ {\rm m}\), \(d<0.74\,\mu{\rm s}\), so integrating the time difference for each radius gives
\[
 \int_d^{1.5}[g(t)-g(t-d)]\,dt
 =\int_{1.5-d}^{1.5}g-\int_0^dg
 \ \ge (159335-C)d .
\]
The preceding material argument now gives \(H_e\ge W_*L(159335-C)/(4\cdot955137)\) for \(C\le159335\ {\rm Pa}\). Positive incidence always gives at least zero. At negligible inward supply the full-gate lower bound is **938.98 J/m²**. At this depth, staying within 900 J/m² requires **\(C>6614\ {\rm Pa}\)** with the same measured density and target assumptions. This \(C\) bounds the cumulative local pressure-moment supply along the tested histories. A spatial cancellation in its volume integral does not establish that bound. [Sliding-window and endpoint proofs](shaped-wall-pressure-driven-refill.md) · [Low-time pressure bound](shaped-wall-buffer-energy-defect.md)

Both tests count gross energy at actual impacts, including repeated impacts, and ignore ion incidence. The full-gate peak readout dominates the area mean on any tested positive-area patch. A device reporting only a full-wall average should weight the lower bound by measured covered area divided by full wall area. A successful transition on the prescribed guide must change at least one measured ingredient of the applicable test. Such a transition could occupy less depth, develop a nonzero matched drift, change composition or density, or import the required pressure moment. The pressure constraint in a protected interior supplies no thickness at the material by itself. [Material readout and operating contract](shaped-wall-protected-pulse-performance.md) · [Relativistic kinetic mixture models](https://arxiv.org/abs/2306.05349)
