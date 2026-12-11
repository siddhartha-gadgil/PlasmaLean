# The specified dilute shaped-wall pulse fails on every observation window

| Field | Value |
| --- | --- |
| ID | N-449 |
| Kind | Fixed-preparation verdict and quantitative uncertainty test for finite observations |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 for the harmonic guide, N-275 and N-285 for the dilute physical preparation and finite-pulse performance, N-299 for the launch pressure, N-308 for the protected interior cut and its Faraday pairing |
| Requires | The prescribed connected harmonic launch for the ignition test. For a delayed gate, the protected N-275 hot region, cold collar, and self-consistent pulse on the stated sufficiently large finite dilation. Magnetic distance uses a spatial RMS guide strength at most 5.2 T on the observing tube. |
| Produces | Rejection of the five-criterion conjunction for this preparation, a joint pressure, traction, field-pairing and force-residual error floor for any normalized finite observation, and a lower bound of 204.1 mT on the spatial RMS separation of time-mean fitted and actual fields when pressure and cut traction are retained. |
| Status | Lean proves the native affine-test reduction, signed exposure inequality, imperfect Faraday pairing estimate, mean-field energy and separation, and the finite-pulse robust-contract verdict. The kinetic pressure and physical cut readings are the analytic inputs identified in N-275, N-285 and N-308. |
| Last updated | 11 December 2026 |

**The fixed N-275/N-285 preparation fails C4.** It meets its conditional 1.5 s thermal operating and absorbed-gain target of 1.69. These facts are compatible because acceptance requires all criteria on the same fields and particles. At ignition its harmonic field requires constant scalar pressure on the connected gas. The measured hot and cold plateaus differ by \(480652.9898795646732\) Pa at every positive physical dilation. Assigning a different equilibrium to this specific operating history cannot repair the discrepancy. [Launch proof at all dilations](shaped-wall-dilute-launch-pressure.md) · [Operating point and its assumptions](shaped-wall-protected-pulse-performance.md) · [Finite-pulse contract](../../PlasmaLean/Theory/Contract/FinitePulse.lean)

At the sufficiently large finite dilation where the protected kinetic pulse exists, one can discard the ignition data, delay the readout, and even ask for scalar force balance only **after averaging the full stress**. The same preparation still fails. If a fit preserves the measured mean pressure and the cut traction, its *time-mean* field must differ from the time-mean pulse field by more than **204.1 mT RMS** for the stated 5.2 T guide bound. This test allows arbitrarily large fluctuations of the actual field about the guide. [Time-resolved interior measurements](shaped-wall-shielded-pulse-equilibrium.md) · [Lean theorems](../../PlasmaLean/Design/FixedPulseVerdict.lean)

## A finite diagnostic with error allowances

Use the laboratory tube of minor radius \(0.81\ell\) from N-308. Let \(\overline{\phantom{u}}\) be its spatial mean, and let \(\langle\cdot\rangle\) be any probability exposure in time supported on the nominal gate. A snapshot, normalized Lebesgue measure on a shifted interval \(0\le a<b\le1.5\), or a weighted series of samples is admissible. The hot population occupies a volume fraction \((0.65/0.81)^2\) with pressure at least 430885 Pa, and the rest has nonnegative scalar pressure. Thus \(\overline{p_{\rm obs}}\ge 430885(0.65/0.81)^2\) at every exposed time. On the cold observation cut, \(p_c=0.0003204353268\) Pa, \(B=H\), and \(E=0\). The comparison uses the traction of the harmonic reference \(H\) and uniform \(p_c\) throughout the tube. [Hot fraction, cold trace and interior normalization](shaped-wall-shielded-pulse-equilibrium.md)

For a fitted scalar pressure \(p_f\) and magnetic field \(F\), let \(W\) be the relative traction moment under the displacement \(X=x\), divided by the enclosed volume, in Pa. Put
\[
 K=\overline{|F-H|^2}/(2\mu),\qquad C=\overline{(F-H)\cdot H},\qquad
 R=3(\overline{p_f}-p_c)+K+C/\mu-W.
\]
The native weak scalar-equilibrium equations imply \(R=0\). This follows by taking the trace of the three affine stress tests and expanding the magnetic square. For a fit balanced only in its averaged stress, integration by parts with the same displacement gives \(\langle R\rangle=0\). Balanced internal sheets are included whenever the physical traction has the prescribed weak trace. The field term in the exposure is the average of the *squared field*.

Every fit satisfies the quantitative bound
\[
 832413.8\ {\rm Pa}+\langle K\rangle
 <
 3\langle|\overline{p_{\rm obs}}-\overline{p_f}|\rangle
 +|\langle W\rangle|+|\langle C\rangle|/\mu+|\langle R\rangle|.
\]
Indeed \(3(\langle\overline{p_{\rm obs}}\rangle-p_c)>832413.8\) Pa, using even \(p_c\le0.001\) Pa. Substitute the averaged identity defining \(R\) and apply the triangle inequality. An instrument bounding space-time mean absolute pressure error also bounds the first term by the spatial triangle inequality. The other three error channels only require their **signed means**. With exact pressure, shielding and traction, the signed force moment itself exceeds 832413.8 Pa. With exact force balance, shielding and traction, the average absolute error in the *mean pressure* exceeds \(832413.8/3>277471.26\) Pa. Multiplying the force moment by a gate length \(b-a\) gives an impulse in Pa s. Shortening a gate lowers this impulse while preserving the normalized force discrepancy.

An imperfect shielding measurement gives a gate-dependent allowance. For the physical field, Faraday's law gives \(C(0)=0\) and \(C'(t)=-u(t)\) with
\[
 u(t)=V^{-1}\int_{\partial D}(n\times E)\cdot H\,dA .
\]
If \(|u|\le L\) from ignition through the exposure, then \(|\langle C\rangle|\le L\langle t\rangle\). The initial value here is at the true launch, including the history before a delayed observation. With exact pressure, traction and averaged scalar equilibrium, an attempt to supply the entire deficit through this drive alone needs \(L>832413.8\mu/\langle t\rangle\) for positive mean elapsed time. For a uniform exposure to the full pulse, \(\langle t\rangle=0.75\) s and \(\mu\ge1.25\times10^{-6}\) H/m, giving **\(L>1.387\ {\rm T^2/s}\)**. The protected physical collar measures \(u=0\). This bound on the error model does not require an assumed collision frequency. [Physical Faraday observation](shaped-wall-shielded-pulse-equilibrium.md)

## A field fit must move even its time average

Use the Hilbert space of vector fields on the observation tube with the spatial RMS norm. The actual field \(B(t)\) obeys \((H,B(t))=\|H\|^2\) on the entire gate by its physical Faraday measurement. Therefore \(\|\langle B\rangle\|\ge\|H\|\), including when the actual field has a large orthogonal component. On the other side the fitted averaged scalar equilibrium with the measured pressure and cut traction satisfies
\[
 \|H\|^2-\langle\|F\|^2\rangle
     =6\mu(\langle\overline{p_{\rm obs}}\rangle-p_c)
     > 2\mu(832413.8\ {\rm Pa}).
\]
A mean fitted pressure error \(e_p\) and mean traction error \(e_W\) reduce the lower bound inside the parentheses by at most \(3|e_p|+|e_W|\), using the same units. The canonical vector-valued integral gives \(\|\langle F\rangle\|^2\le\langle\|F\|^2\rangle\) by the positivity of \(\langle\|F-\langle F\rangle\|^2\rangle\). These two inequalities quantify the cost of introducing field fluctuations in a fit.

In particular, with the exact pressure and traction readings, let \(d=\|\langle B\rangle-\langle F\rangle\|\). If \(d\le0.2041\) T, then \(0<\|H\|-\|\langle F\rangle\|\le d\). For \(\|H\|\le5.2\) T, this would give
\[
 2\mu(832413.8)<\|H\|^2-\|\langle F\rangle\|^2
        \le 0.2041(10.4-0.2041)<2(1.25\times10^{-6})(832413.8).
\]
Hence **\(d>0.2041\ {\rm T}\)**. The estimate uses the spatial RMS of the *vector difference* between the two time means. It also lower-bounds the RMS space-time difference by Jensen's inequality. The 5.2 T ceiling is an assumption on the reference guide inside this observation volume. The \(832413.8\) Pa uncertainty bound applies without that ceiling. A fit that truly preserves both the measured Faraday pairing and the mean pressure/traction is already excluded independently of its field distance. [Earlier field-fit estimate with different measurements](shaped-wall-burn-equilibrium-distance.md)

## What the verdict covers

The theorem \(\texttt{fixed_pulse_verdict}\) accepts the same \(\texttt{PhysicalInputs}\) used to prove the protected operating point. At an admissible input the realization predicate selects that specified pulse history. A candidate equilibrium must account for an interior cut observed on that same preparation. If the combined pressure, traction and magnetic-pairing discrepancies fit within the 832413.8 Pa budget, the theorem concludes both the positive \(\texttt{FinitePulsePerformance}\) ledger and the negation of the full \(\texttt{RobustDesign}\) predicate. The equilibrium hypothesis only requires the signed time-mean force test. Ignition at other dilations is covered separately by the connected harmonic launch theorem, even when kinetic continuation to 1.5 s has not been established. No numerical upper bound on the requisite kinetic-continuation dilation enters either algebraic test. [End-to-end theorem](../../PlasmaLean/Design/FixedPulseVerdict.lean) · [Fixed-launch robust theorem](../../PlasmaLean/Design/DiluteLaunchPressure.lean)

Other particle loadings on this wall can change the pressure inside the measured tube, the traction on the cut or the field at launch. The finite-pulse contract requires their pressure, fields, transport, stability and gain on a common trajectory. The present verdict is definitive for the specified dilute preparation and for other histories that independently reproduce the stated observations.
