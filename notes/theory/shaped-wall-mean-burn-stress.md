# Can unresolved field fluctuations support the burning plasma?

| Field | Value |
| --- | --- |
| ID | N-291 |
| Kind | Finite-time averaged force balance and endpoint momentum test |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-246 for total momentum conservation, N-275 and N-284 for the large-dilation kinetic pulse, N-285 for the finite operating point, N-288 for the compact pressure test |
| Dependency requirement | Time averages use the same bore, spatial test, time measure and operating history for all fields and pressures. The numerical bounds use the dilute-edge pressure observation and guide strength. The endpoint deduction also uses the stated bound on the remaining stresses. |
| Produces | A lower bound on the magnetic fluctuation power, a test for force balance after time averaging and a bound on finite-time momentum storage |
| Status | Lean checks the Bochner-integral identity for magnetic stress, the covariance estimate, the averaged work budget and the SI implications. The reduction of the kinetic PDE to physical stress and the large-dilation estimates are analytic. |
| Last updated | 10 December 2026 |

Suppose that the **time-averaged** magnetic field stays within 1 mT RMS of the guide. If unresolved magnetic fluctuations alone support the measured hot and cold pressures over the 1.5-second dilute-edge operating interval, those fluctuations must exceed **522 mT RMS**. If fluctuations are instead at most 10 mT RMS, the mean field must move more than **28 mT RMS** from the guide. Both tests allow 10 kPa of measurement error on each pressure. They apply to averages over any common subinterval on which the operating measurements hold. [Lean proofs](../../PlasmaLean/Design/MeanBurnStress.lean) · [Earlier instantaneous pressure and field test](shaped-wall-burn-equilibrium-distance.md)

## What a magnetic diagnostic would have to miss

Let the bore inner product be the Euclidean field inner product integrated against physical volume divided by bore volume. Take the compact displacement of N-288 and its dimensionless stress multiplier \(A=(\operatorname{div}X)I-2\operatorname{sym}\nabla X\) with \(\|A\|\le1.000001\). Use the same test at every observation time. Write \(H\) for the harmonic guide, \(M=\mathbb E_t B(t)\) for the mean magnetic field and \(b(t)=B(t)-M\) for the centered fluctuations. The time measure is normalized to one. Bounded continuous measurements on the closed pulse suffice for all the integrals below.

\[
 \mathbb E_t\langle B(t),A B(t)\rangle
  =\langle M,AM\rangle+\mathbb E_t\langle b(t),A b(t)\rangle,
 \qquad
 \left|\mathbb E_t\langle b(t),A b(t)\rangle\right|
       \le\|A\|\,\mathbb E_t\|b(t)\|^2 .
\]

Each term linear in \(b\) integrates to zero. These identities apply to time-varying currents and to any sampling measure shared by the inputs. Spatial smoothing of the diagnostic would require its own error allowance. Define \(d=\|M-H\|\), \(\sigma^2=\mathbb E_t\|b(t)\|^2\), and let \(P_*\) bound the remaining normalized work in the averaged compact stress test, in pascals. A necessary condition for a pressure contrast with mean lower bound \(g\) is

\[
 2\mu_0\alpha g\ \le\ 2\mu_0P_*+
       \|A\|(2\|H\|d+d^2+\sigma^2).
\]

Only the motion of the mean field receives the cross term with the strong guide. Thus a zero-mean fluctuation of a specified RMS strength is much less effective in this test than a shift of the same size in the mean field. The sign and orientation of the actual covariance may make its contribution smaller still.

The declared D, T and electron floors imply at least 429,000 Pa in the homogeneous hot region. The cold annular measurement is at most 1 Pa. The normalized pressure weight satisfies \(\alpha\ge0.277\). Allowing the two errors gives \(g\ge408999\) Pa. With \(\mu_0\ge1.25\times10^{-6}\) in SI and \(\|H\|\le5.01\) T, the zero-remainder requirement becomes

\[
   0.28323\ \mathrm T^2 < 2(5.01\ \mathrm T)d+d^2+\sigma^2 .
\]

This yields the two bounds above. In particular, averaging the pressures and keeping just the mean magnetic field cannot certify a force-balanced pulse. The covariance has a measured cost. No minimum observation time or decorrelation time enters this identity. The stated kinetic continuation supplies \(\|B(t)-H\|\le1\) mT at sufficiently large dilation. Jensen and the Hilbert variance identity give both \(d\le1\) mT and \(\sigma\le1\) mT. At those values the mean work missing from the magnetic and scalar-pressure terms exceeds **109 kPa**. [Finite operating model and its physical assumptions](shaped-wall-protected-pulse-performance.md) · [Local kinetic comparison](shaped-wall-slow-profile-transport.md)

## Where a finite pulse can put the momentum

For the physical momentum equation use uniform time averaging over \([0,T]\). Let \(G\) be the density of total momentum of the four charged species, free neutrons and electromagnetic field. Let \(\Pi\) include all particle momentum fluxes and the full Maxwell stress in the momentum-flux convention. Internal nuclear and collisional sources conserve total momentum when both outgoing products are counted. The compact support of \(X\) removes surface traction. Subtract the vacuum guide's weak identity. Then

\[
 \frac{1}{T V_c}\int [G(T)-G(0)]\cdot X\,dx
       = \mathbb E_t\frac{1}{V_c}\int(\Pi-\Pi_H):\nabla X\,dx .
\]

In applying the pressure test to this full balance take the scalar part of the **total particle momentum flux**. In the hot region neutrons add a nonnegative scalar pressure. None reach the protected cold annulus during this pulse, and the charged pressure there is below 1 Pa. The weighted contrast therefore still has the stated lower bound. The particle deviatoric stress and the electric Maxwell stress must be counted separately. Under N-275's weighted, fixed-time comparison these terms can be made small. In each frozen homogeneous model all particle distributions are isotropic, and \(E=0\). Weighted Cauchy–Schwarz controls every matrix entry of the difference in the charged momentum flux by \(O(1/s)\), since \(|p_iv_j|\le c|p|\). For free neutrons, integrate the binary gain along their straight characteristics. Its smooth, compact momentum support and the charged local comparison give the same \(O(1/s)\) bound on a fixed causal neighborhood. The frozen reference on that entire neighborhood uses the launch data at the observation center. The electric stress is \(O(1/s^2)\). The normalized integral of each against the uniformly bounded \(\nabla X\) obeys the same rate. Here \(s\) is dilation in units of a fixed reference length. The scale sufficient to put their sum below 1 kPa has no numerical evaluation. [Local finite-speed solution and neutral source](shaped-wall-causal-burn.md) · [Total finite-pulse momentum equation](shaped-wall-finite-pulse-virial.md)

Use the additional 1 kPa error allowance and \(\|X\|_\infty<0.263\ell\). The radial multiplier attains its maximum at the inner matching radius and the toroidal factor differs from one by less than \(2^{-44}\). At \(T=1.5\) s the preceding inequality now requires

\[
 \frac{1}{V_c}\int |G(T)-G(0)|\,dx
     >\frac{615000}{\ell/\mathrm m}\ \mathrm{kg\,m^{-2}s^{-1}} .
\]

The launch has zero total momentum density. This is a lower bound on the mean magnitude of the total momentum density subsequently stored in the bore. It permits counterstreaming in different spatial regions and zero total vector momentum. Its inverse-length scaling is compatible with small local currents at large dilation. A periodic extension that returns the entire momentum density to its initial value while keeping these same averaged pressures, fields and stress bounds over its whole period is excluded. A recovery phase with different pressure or magnetic stress must enter the cycle average on its own data.
