# A short thermal flight excludes a calibrated cold edge at finite device size

| Field | Value |
| --- | --- |
| ID | N-442 |
| Kind | Finite-size source and gross-incidence exclusion for a measured cold material layer |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-275 kinetic equation, N-285 1.5 s operating budget, N-416 common electron target and N-440 high-energy subshell |
| Requires | A stationary specular material, zero electric field, a regular incoming electron mild trace, and the stated common positive thermal source on the material's 20 µm gas side. The rate benchmark is an explicit optional calibration of the adopted BGK operator. |
| Produces | At electron relaxation rate at least 19,700/s, the material receives over 645 W/m² at every time after the first 2.6 ps, exceeding the finite operating budget. The result needs neither a large-dilation limit nor a count of repeated impacts. |
| Status | Geometric path containment and kinetic identification are manuscript arguments. Lean verifies the relativistic speed bound, path lengths, positive-source factor, rate normalization, incidence, finite gate integral and detector-fraction test. |
| Last updated | 11 December 2026 |

**A fuel-free, pressure-matched D/e edge with the specified thermal source fails the 1.5-second pulse if its electron BGK rate stays above \(19{,}700\ {\rm s^{-1}}\) in the last 20 µm of gas.** Its electrons alone deliver over \(645\ {\rm W/m^2}\) at each material point after the first 2.6 ps, against a total allowance of \(600\ {\rm W/m^2}\). Gross incidence exceeds \(967\ {\rm J/m^2}\) over the gate, against \(900\ {\rm J/m^2}\) allowed. The test works at finite size on the actual shaped vessel and permits positive inward transport of pressure. [Operating readout](shaped-wall-protected-pulse-performance.md) · [Lean inequalities](../../PlasmaLean/Design/ColdEdgeCollisionClock.lean)

## A distance bound on every contributing trajectory

Use the N-416 observations in the gas within 20 µm of the material. The neutral D/e gas has each species count in \([10^{22},6\times10^{22}]\ {\rm m^{-3}}\), zero matched momentum and scalar pressure \(h(t)\). Its energy-matched thermal electron target dominates a common constant radial phase density \(G_*\) on the shell \(80\le |\boldsymbol p|^2/(2m_e j_0)\le160\) eV, where \(j_0\) converts eV to J. The N-440 restriction of the N-416 shell gives \(\int K G_*\,d^3p>9700\ {\rm J/m^3}\); speeds there exceed \(5.2\times10^6\ {\rm m/s}\). Alternatively the target, shell energy and rate can be supplied as measurements. [Common thermal source](shaped-wall-variable-target-refill.md) · [Subshell energy](shaped-wall-spatial-electron-shielding.md)

For \(E=0\), magnetic flights conserve momentum magnitude, as do specular reflections at the stationary material. Since \(|v|\le|\boldsymbol p|/m_e<7.6\times10^6\ {\rm m/s}\) throughout the shell, every regular backward flight of duration \(\tau=2.6\times10^{-12}\) s from the wall has length less than \(19.76\) µm. Every point of its path has Euclidean distance to the material at most this length, regardless of how the field bends the flight or how many reflections it makes. Boundary regularity here means that the incoming solution has the usual positive characteristic formula with conservative reflection almost everywhere in crossing measure, including across any intervening returns. The argument does not use an assumed gyroradius, the distance to the hot core or an asymptotic estimate on wall curvature.

Let \(A=\int_{t-\tau}^t\nu(s,X_s)\,ds\) be the electron optical depth on the path, with \(t\ge\tau\). Nonnegative initial data and the mild gain–loss formula with the common target imply
\[
 f_e(t,y,p)\ge G_*(p)\,[1-e^{-A}]\ge G_*(p)\frac{x}{1+x}
 \quad\text{whenever } 0\le x\le A.
\]
The last estimate is \(e^A\ge1+A\). The electron model has no nuclear loss and retains all kinetic incidences of a reflected particle in the material readout. The integral of the one-way normal cosine over a full sphere of directions with normalized uniform measure is \(1/4\). The reference shell power is therefore
\[
 Q_*=\int K(v\cdot n)_+G_*\,d^3p
 > 9700(5.2\times10^6)/4
 =1.2610\times10^{10}\ {\rm W/m^2}
\]
at each material point. A uniform rate floor of \(19700\ {\rm s^{-1}}\) supplies \(x=5.122\times10^{-8}\). Hence \(Q_e>645\ {\rm W/m^2}\). Integrate from \(\tau\) to \(1.5\) s, crediting zero heat before \(\tau\), to get the stated finite-pulse failure. This proof also applies when each observed characteristic accumulates the required optical depth by a nonuniform rate. [Incoming positive-source comparison](shaped-wall-variable-target-refill.md)

## A literature calibration and a pathwise diagnostic

For comparison specify the BGK collision clock as a stated fraction of the NRL thermal electron-frequency benchmark for a singly charged background,
\[
 \nu_{\rm ref}=2.91\times10^{-6}\,
 n_e[{\rm cm^{-3}}]\,\ln\Lambda\,\theta[{\rm eV}]^{-3/2}\ {\rm s^{-1}} .
\]
Use the temperature of the *matched target* for this calibration. The density interval and \(24\le\theta<600\) eV follow from N-416. With the separately specified \(\ln\Lambda\ge1\), the reference rate exceeds \(1.97\times10^6\ {\rm s^{-1}}\). Thus any clock uniformly at least **one percent** of this reference fails the finite gate. This is a model test for any BGK closure with the stated clock. A Landau or Fokker–Planck operator would require its own lower estimate for populating the incoming shell; equating its thermal collision frequency to a BGK gain operator does not establish that estimate. [NRL Plasma Formulary, fundamental plasma parameters](https://library.psfc.mit.edu/catalog/online_pubs/NRL_FORMULARY_19.pdf#page=29)

At the full reference lower rate the same calculation gives over \(64{,}580\ {\rm W/m^2}\) for the 20 µm source layer. Already a \(0.1\) ps lookback fits inside \(0.8\) µm and gives over \(2480\ {\rm W/m^2}\) there if the common target and rate are measured in just this smaller neighborhood. For nonuniform histories consider the incoming shell measure \(K(v\cdot n)_+G_*\,d^3p\,dA\,dt\), normalized on \([\tau,1.5]\) and the full material. If only a fraction \(b\) of this measure has \(A\ge(1.97\times10^6)\tau\) with the required common target on its paths, the total fluence per area is at least \(b(64580)(1.5-\tau)\). Passing the 900 J/m² cap requires \(b<0.0093\). This is a detector-weighted fraction of histories. The independent repeated-return proof bounds a gas volume-time fraction at sufficiently large finite dilation. In that latter regime a uniform BGK lower multiplier \(k\ge0\) of the same benchmark would have to satisfy \(k<2\times10^{-11}\), by \(\min(k\,1.97\times10^6,1)\le\langle\min(\nu,1)\rangle_S<0.000039\) in seconds. The one-percent short-flight exclusion requires only the local measured layer. [Repeated-visit volume and rate comparison](shaped-wall-spatial-electron-shielding.md)
