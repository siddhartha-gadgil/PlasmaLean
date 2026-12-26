# First triton arrivals exclude the sharp finite-gap candidate at any operating duration

| Field | Value |
|---|---|
| ID | N-331 |
| Kind | Finite physical standoff, absolute gross first-contact dose and absorbed-gain exclusion |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-318 fixed guide and hot pressure, N-320 Maxwell–Jüttner launch, N-322 gross first-contact monitor, N-324 finite-speed access, N-329 cylindrical clearance, N-330 fixed-clearance curved ideal branch and startup budget |
| Dependency requirement | The wide sharp 15 keV hot launch at nominal triton density, bounded magnetic field with zero electric field up to first contact, the N-330 enclosing liner and the stated gross and absorbed-gain operating readouts |
| Produces | An absolute first-contact dose across up to 19.05 mm of vacuum, a gross wall cap exclusion allowing finite-rate interruptions, and rejection of absorbed break-even at every pulse duration under the stated inventory and startup accounting |
| Status | Lean checks the Jüttner energy and angular band, mass-shell bounds, integrated angular-flight inequality, curvature and clearance allowances, first-arrival and interruption budgets, and the native finite-pulse exclusion. The spatial geometry, Lorentz angular-speed estimate and physical monitor identification are manuscript inputs. |
| Last updated | 11 December 2026 |

Even with a two-centimetre-scale gap, the sharp N-330 hot launch is incompatible with the proposed **600 W/m² gross material-incidence limit**. Tritons initially carrying 195–255 keV provide a first-arrival dose exceeding \(8.7\times10^{-6}\) J per square metre of plasma surface in less than 9.1 ns. The proof uses a small part of the 15 keV distribution and permits one percent of these trajectories to be interrupted. Over shorter pulses the specified startup energy and D–T event-rate cap already exclude absorbed gain of at least one. Together these facts rule out every pulse duration for this operating candidate even if particles are allowed to enter the annulus. [Fixed-clearance ideal branch](shaped-wall-uniform-tilted-collar.md) · [Prompt arrivals at a micrometre standoff](shaped-wall-thermal-sheet-first-contact.md) · [Lean proofs](../../PlasmaLean/Design/FiniteGapTritonDose.lean)

## The physical gap and its signed distance

Fix a member of the sufficiently weakly shaped N-330 family, on the wide third torus with \(0.68<A<0.70\), physical minor radius approaching \(4A\) metres, 5 T guide normalization and 480652.9902 Pa initial hot pressure. N-330 chooses a fixed circular-limit gap inside the N-329 stability window of at most 19 mm, and produces a true magnetic liner and a core converging in \(C^2\) on each cell. The wave number, major radius and number of cells may change along this sequence. The estimates here use a fixed physical neighborhood with uniform local geometry across these repeated cells. [N-329 stable cylinder window](shaped-wall-tilt-window.md) · [N-330 analytic continuation and energy margin](shaped-wall-uniform-tilted-collar.md)

Let \(s\) be signed physical distance to the plasma, positive towards the liner. On sufficiently weak members the liner is a graph over the interface of height at most **19.05 mm everywhere**. Its total area \(S_L\) is below \(1.1S\), where \(S\) is the area of the hot interface. In the circular limit the ratio is \((a+h)/a\le1.007\). On the inward normal segments to depth 0.6 mm the volume Jacobian exceeds 0.99. The signed-distance function is smooth on a 4 cm tube and satisfies the one-sided bound

\[
                  \nabla^2 s\ \ge\ -0.05\,{\rm m^{-1}}\,I.
\]

The sign matters. In the limiting straight cylinder \(s=r-a\), whose Hessian has eigenvalues \(0,0,1/r\). The bent chart and true surfaces converge in \(C^2\). On a smaller fixed tube the principal curvatures of the parallel surfaces vary continuously by the parallel-surface formula, with denominator bounded away from zero. The nearly circular graph has uniform embedded normal charts at this scale by its convergence in the minor disk and the explicit major-circle embedding. Thus its least eigenvalue can be made greater than the stated negative bound even though the *largest* curvature is of order \(1/a\). The original N-322 absolute Hessian bound alone would cost too much distance in this calculation. The entire part between the two tori also has \(|B|\le5.12\) T for sufficiently weak shapes, by N-330's convergence to the exterior vacuum \(z e_u+v(a/r)e_\theta\), whose maximum strength is below 5.12 T at the hot side. Take \(E=0\) during the flights. [Nominal field ceiling](shaped-wall-fixed-guide-tilted-sheet.md)

## A fast triton can reach this liner

Launch isotropic Maxwell–Jüttner tritons with temperature \(\Theta=15\) keV and density \(n_T=5\times10^{19}\,{\rm m^{-3}}\), constant all the way to the hot boundary. With \(x=K/\Theta\) and \(\tau=\Theta/(m_Tc^2)\), the number measure in energy is proportional to

\[
    \sqrt x e^{-x}(1+\tau x)\sqrt{1+\tau x/2}\,dx .
\]

The normalizing integral is below one at this triton temperature, by N-322's gamma-integral bound. On \(13\le x\le17\) the unnormalized integral exceeds \(3.6(e^{-13}-e^{-17})>7.9\times10^{-6}\). The latter follows even from \(2.7<e<2.72\). An isotropic direction has probability \((1-\cos0.07)/2>0.0012\) to lie within 0.07 rad of the **outward normal at birth**. Energy and direction are independent. For 195–255 keV the relativistic mass shell gives speeds between \(3.52\times10^6\) and \(4.1\times10^6\) m/s. For example \(4.99\times10^{-27}\le m_T\le5.02\times10^{-27}\) kg puts \(K/(m_Tc^2)\) between \(6.915\times10^{-5}\) and \(9.12\times10^{-5}\). [Full-core thermal preparation](shaped-wall-hot-core-thermal-retention.md) · [CODATA fundamental constants](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=45)

Follow a selected triton until first liner contact. Its speed \(v\) and energy stay constant for magnetic-only motion, including across a bounded field jump without an impulse. Its unit direction on the sphere has angular speed at most \(|q||B|/(\gamma m_T)\le\Omega=1.65\times10^8\ {\rm s^{-1}}\). Arc length bounds spherical distance, so its angle to the fixed birth normal \(n_0\) is at most \(0.07+\Omega t\). Choose the common flight time

\[
                T_*=(\pi/2-0.07)/\Omega<9.1\ {\rm ns}.
\]

The comparison velocity stays nonnegative through this time. In the absence of an earlier hit, integrating its projection yields

\[
 n_0\cdot(X(T_*)-X(0))
 \ge\int_0^{T_*}v\cos(0.07+\Omega t)\,dt
 =\frac{v(1-\sin0.07)}{\Omega}\ \ge\ 19.84\ {\rm mm}.
\]

The flight length is below 37.4 mm. Every point on the straight chord from birth to the hypothetical endpoint lies within that distance of the birth point, hence in the 4 cm signed-distance tube. Taylor's inequality with the Hessian lower bound costs at most \(0.05(0.04)^2/2=0.04\) mm. Birth at inward distance at most 0.6 mm therefore yields \(s(X(T_*))\ge-0.6+19.84-0.04=19.20\) mm, outside the enclosing liner. Continuity forces first contact sooner. This argument only bounds the field along unimpeded paths up to the first hit. It requires no magnetic gyrocentre approximation. [Relativistic access and a finite time horizon](shaped-wall-thermal-tail-access.md)

## Incident energy and a finite pulse

For any total interruption hazard bounded by \(10^6\ {\rm s^{-1}}\) along these paths, at least \(e^{-10^6 T_*}>0.99\) survive without interruption. This covers specified Poisson velocity resets, including the N-321 rate of one per second, or a known total removal rate with this conditional bound. The estimate counts the uninterrupted fraction only. A continuous angular diffusion would require a separate noise allowance. The tritons counted per unit hot-interface area are at least

\[
 (5\times10^{19})(0.0006)(0.99)(7.9\times10^{-6})(0.0012)(0.99)
 = 2.7874044\times10^8\ {\rm m^{-2}}.
\]

Each first incidence carries at least 195 keV. Their dose exceeds \(8.7\times10^{-6} S\) J. A gross flux capped everywhere at **800 W/m²** could accumulate only \(800(1.1 S)(9.1\times10^{-9})<8.01\times10^{-6}S\) J. Thus an 800 W/m² cap is exceeded somewhere in space and time, and the nominal 600 W/m² limit fails. The calculation allows a general readout measure dominated by the stated spatial supremum. Returning reflected particles cannot undo gross first incidence. Net heat deposition at a specular material would require a different readout. [N-321 scattering experiment](shaped-wall-hot-core-scattering.md) · [Pulse readouts](../formalization/00-model-contracts.md)

There is a separate short-duration energy test. Use the N-330 operating inputs of at most 0.18 D–T events per loaded triton per second while the modeled history runs, 17.589 MeV of fusion energy per event, at least 1 eV of absorbed startup energy per initially loaded triton, and nonnegative absorbed auxiliary energy. These are explicit reaction-rate and inventory assumptions, not universal bounds on fusion kinetics. A gate shorter than \(T_*\) produces less than 0.029 eV of gross fusion energy per loaded triton, already insufficient for absorbed gain one. A longer gate includes the wall failure just proved. The native theorem rejects **every duration** for the conjunction of absorbed break-even and the nominal gross limit on this sharp candidate; the proof still applies if occupancy in the vacuum gap is tolerated. [Short-pulse energy accounting](shaped-wall-uniform-tilted-collar.md) · [Finite-pulse contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

A sufficiently depleted hot tail near the surface, a different liner location or geometry, forces or impulses that redirect the selected cohort, and a different wall-energy specification alter the inequalities above. The exclusion concerns the stated sharp launch and prescribed operating point. The three ideal geometric and equilibrium results of N-330 and the broader problem of a diffuse pressure-bearing stellarator retain their separate scopes.
