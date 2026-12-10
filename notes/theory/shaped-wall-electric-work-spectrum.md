# How electric work constrains thermal spectra during a finite pulse

| Field | Value |
| --- | --- |
| ID | N-281 |
| Kind | Finite-time kinetic obstruction and two-energy diagnostic |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-230 for energy-dependent stationary distributions, N-275 and N-279 for the hot fuel and tritium-free cold gas, N-278 for the odd shell equation |
| Dependency requirement | One massive charged species maintains a laboratory-isotropic momentum distribution throughout an open time interval. Its kinetic source is momentum-even. The gas connects the sample points by a regular path with bounded electric work. The approximate diagnostic uses the actual residual in the log of a positive spectrum on selected shells. |
| Produces | Translated kinetic-energy spectra, exclusion of a truncated cold-edge tail, a test for loop electromotive force, and a quantitative endpoint temperature-slope mismatch |
| Status | Lean proves the shell cancellation, path differentiation and integration, support obstruction, decay of periodic tails, loop-work bound and fitted-slope test. The passage from the kinetic equation to those hypotheses and the geometric interpretation of the loop integral are analytic. |
| Last updated | 10 December 2026 |

A finite electric potential drop can move a thermal tail up or down in energy. It cannot turn an unbounded positive tritium tail into a tritium-free edge if the tritium stays isotropic and its sources stay momentum-even everywhere between the two. This conclusion holds for a single species in a time-dependent plasma, including an imposed electric field, net volume charge, or an electrically biased boundary. It gives an independent test for both shaped-wall burn preparations. [Formal results](../../PlasmaLean/Theory/Kinetic/ElectricWorkSpectrum.lean) · [Kinetic preparations](shaped-wall-causal-burn.md)

## Transport in kinetic energy at one instant

At an interior time, write the phase density as \(F(x,K)\), with \(K=e-m\), \(e=\sqrt{m^2+r^2}\), \(r=c|p|\), and rest energy \(m\). Measure both energy and electric work in joules or convert both to keV. Direction reversal in the time-dependent kinetic equation eliminates the time derivative and the even source. The resulting identity in N-278, together with \(dK/dr=r/e\), gives

\[
 \nabla_x F + q E\,\partial_K F=0\qquad(K>0).
\]

Allow \(E\) to be time-dependent and to have circulation. Along a piecewise smooth spatial path \(x(s)\) from the core to the edge set \(W(s)=q\int_0^s E(x(u))\cdot x'(u)\,du\). For any starting energy \(K\) such that \(K+W(s)>0\) on the entire path, the chain rule gives

\[
 F(x(L),K+W(L))=F(x(0),K).
\]

The comparison holds at one fixed physical time. The charge can have either sign. A compact trajectory in regular fields has bounded work, so all sufficiently high energies are available. Classical stationary electrostatic Vlasov solutions use the particle-energy invariant and allow different trapped populations where a classically accessible region ends. Here the positive-energy qualification serves an analogous purpose, and the path is available because all momentum directions satisfy the local shell law. [N-278 momentum reversal](shaped-wall-isotropic-charge.md) · [Schamel, stationary electrostatic waves and trapped populations](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/abs/nonlinear-electrostatic-plasma-waves/D4545CFE50C94EE2B73C9D29E4AFEA93)

Both shaped-wall launches have an initial Jüttner tritium tail and a tritium-free edge. During the protected burn the hot homogeneous tritium law retains a positive part of its original tail at every finite momentum. The BGK loss rate is bounded and the selected fusion channel has a parent cutoff. The cold control region retains zero tritium. At an interior time of sustained isotropy the displayed translation would equate a positive high-energy core value to zero in the cold region. Lean's `no_truncated_edge` also allows the edge to have fuel below any finite cutoff. For the actual BGK mixture and reaction, simultaneous isotropy of the charged species makes the sources even. If another species drives an odd source, that source enters the test. Integrating the constraint in momentum or prescribing the global charge is unnecessary. [Pressure-matched launch](shaped-wall-isobaric-causal-burn.md) · [Homogeneous burn and moment bounds](shaped-wall-coupled-collisional-burn.md)

## Closed paths and magnetic induction

For a closed path the high-energy spectrum at its base is invariant under translation by the loop work. Reverse the orientation if necessary to make nonzero work positive. Repetition gives \(F(x,K+nW)=F(x,K)\) for every natural number \(n\), at sufficiently high \(K\). If the tail tends to zero, the whole tail above that threshold must vanish. An unbounded positive decaying tail at the base therefore requires zero loop work. This conclusion extends to every loop in its connected gas component by adjoining a path out from the base and returning along the reversed path. Their contributions cancel and their excursions in work are bounded.

With regular \(E\) and nonzero charge, the vanishing periods give a single-valued electric potential on that component even in a solid torus. Maxwell–Faraday then gives zero instantaneous magnetic time derivative in its interior. Gauss's law permits a nonconstant electrostatic potential where additional charge or boundary biases supply it. An energy-truncated population can avoid the circulation argument when no starting energy stays in the occupied tail on the path.

There is a quantitative loop measurement. On a loop through a thermal spectrum with \(\log F=a-K/\theta\), an absolute bound \(d\) on the integrated logarithmic residual gives \(|q\oint E\cdot dx|\le\theta d\). At 15 keV, \(d\le0.01\) gives at most 150 eV per particle, or 150 volts for a singly charged species. The fitted log law needs to hold at both sampled energies at the same point. For a merely approximate fit, add its two endpoint errors to the residual budget. [Loop theorem and units](../../PlasmaLean/Theory/Kinetic/ElectricWorkSpectrum.lean)

## A test on a finite measured band

On a path where \(F>0\), apply the same derivative to \(\log F\). For a starting energy \(K_i\) its defect is the derivative of \(\log F(x(s),K_i+W(s))\). Bound its absolute integral by \(D_i\). The endpoint log discrepancy is then at most \(D_i\). An observed spectrum can be used directly for this calculation. If an isotropic fit is used instead, the residual must bound the effect of the actual odd distribution and its time derivative and of any odd source under the given model.

Suppose the measured endpoint logs are within specified errors of \(a-\beta_h K\) and \(b-\beta_c K\) at two starting energies and their two translated endpoint energies. Add both endpoint fitting errors to each corresponding integral allowance to obtain \(d_i\). Subtracting the two endpoint comparisons eliminates the unknown normalization and work:

\[
  |\beta_c-\beta_h|\,|K_1-K_0|\le d_0+d_1 .
\]

For endpoint temperatures 15 keV and 0.1 keV, two samples separated by one keV require at least one allowance to be **at least \(149/30\)** in natural log units. This example applies to a common species with positive spectral density on both ends. The tritium support test uses the unlogged density and works with a truly empty cold tail. Neither discrepancy gives a number of lost particles or a deposited heat flux without the separate phase-space and surface measures required by the operating contract. [Finite-pulse heat and inventory specification](../reasoning/2026-12-10-finite-thermal-transport/README.md)

## An exact mixture with a hot pressure temperature and a cold edge

The tail test allows substantial variation in the ordinary pressure temperature of a nonthermal mixture. In a bounded vessel choose a smooth electrostatic potential whose potential energy for the chosen species, \(U=q\phi\), is zero near the boundary and positive and constant on an interior patch. Prescribe two positive contributions to a stationary collisionless law, proportional to \(\exp(-(K+U)/15)\) and \(\exp(-(K+U)/0.05)\) in keV units. Choose their constants, including their distinct Jüttner partition functions, so their **number densities** at the edge have ratio \(1:999\). A scalar law in \(K+U\) satisfies the transport equation in any stationary magnetic guide and has specular boundary values. Its number current vanishes. A fixed background charge \(\rho_{\rm ext}=-\epsilon_0\Delta\phi-qn\) supplies Gauss's law. This example uses an imposed charge distribution and has no fusion or relaxation.

Raise \(U\) at the core by \(\log(2997)/(20-1/15)\) keV, approximately 0.4016 keV. The number ratio there becomes \(3:1\). Each component has \(p_i=n_i\theta_i\), so the mixture has pressure temperature \(p/n=11.2625\) keV at the core and \(0.06495\) keV at the edge. The slope at asymptotically high energy is still \(-1/15\) per keV in both regions, and the cold edge retains a nonzero tail. The small electrostatic shift acts mainly on the cold component. The example identifies both physical inputs one would have to supply to use this mechanism on the shaped wall, the long-lived nonequilibrium mixture and the source of the required space charge. [Exact ratios and pressure-temperature calculation](../../PlasmaLean/Theory/Kinetic/ElectricWorkSpectrum.lean)
