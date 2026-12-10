# First wall contact from the energy available to a self-consistent Maxwell field

| Field | Value |
| --- | --- |
| ID | N-268 |
| Kind | Finite-time kinetic obstruction on the original shaped vessel |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-220, N-229, N-246, N-258, N-262 |
| Dependency requirement | The actual toroidal enclosure, the harmonic guide at the fixed vessel flux, Lorentz characteristic transport to first contact, and the electromagnetic energy above that guide |
| Produces | Species-resolved first-contact fractions and a minimum electromagnetic energy required to steer the fuel away from the wall |
| Difficulty | Collisional diffusion during a first flight, the material response after contact and the larger minor-scale family |
| Status | The probability and energy estimates below are mathematical deductions for the stated transport. The default Lean module checks the weighted impulse inequality, concentration and momentum comparisons, phase-weighted energy estimate and numerical consequences. Characteristic transport, cut-flux Hodge orthogonality and the Gaussian comparison are manuscript reductions. |
| Last updated | 10 December 2026 |

For the shaped-wall family with reference minor scale \(\ell\le10\) nm, a 15 keV D–T–electron launch, and available electromagnetic energy at most **100 keV per loaded D–T pair above the harmonic guide**, more than **90% of each fuel species and 83% of the electrons reach the wall**. The deadlines are 0.44 ps for the fuels and 6 fs for electrons. The varying electric field and the nonharmonic magnetic field can have arbitrarily large local peaks. Conversely, keeping even half of one fuel species from first contact through its deadline requires **over 4.3 MeV per loaded pair** of available electromagnetic perturbation energy, under the same collisionless and geometry assumptions. The field-energy requirement also applies to an actively driven sheath. [First-contact geometry](shaped-wall-coil-scale.md) · [Formal bounds](../../PlasmaLean/Design/MaxwellFirstContact.lean)

## Physical state and available energy

Use the fixed N-220 solid torus, of major radius \(R=N\ell\). Its outer tube radius is \(a\le2.1536\ell\), and \(N\ge1{,}013{,}916{,}310\). Thus every member with \(R\le10\) m satisfies the minor-scale condition. Larger \(R\) qualifies whenever the actual ratio \(R/N\) does. Let \(H\) be its vacuum harmonic field at the **actual** magnetic cut flux. Use a launch normalization with \(\sup|H|\le5.2\) T. The test imposes no such supremum on the subsequent field \(B\).

Initialize D and T with the same spatial density \(n(x)\le n_0=5\times10^{19}\,\mathrm{m^{-3}}\), electrons with \(2n(x)\), and at each birth position an isotropic centered Maxwell–Jüttner momentum law at \(\Theta=15\) keV. Put \(N_0=\int n(x)\,dx>0\). The plasma can occupy only a fraction of the volume. Let \(N_s=N_0,N_0,2N_0\) for the three species. Track their actual relativistic Lorentz trajectories before first contact. The argument requires volume-preserving characteristic transport in \((x,p)\) up to stopping, which holds for regular relativistic Vlasov characteristics because their six-dimensional force field is divergence free. It also applies to the surviving no-interruption part of a transported population with nonnegative killing. A global weak solution without an identified characteristic flow requires a separate transport argument. [Bounded-domain relativistic Vlasov–Maxwell equations](https://doi.org/10.1002/mma.7070)

Write \(b=B-H\) and measure, in keV per loaded pair,
\[
 {\cal U}=\sup_{0\le t\le T}\frac{\epsilon_0}{2N_0 j_{\rm keV}}
     \int_D (|E|^2+c^2|b|^2)\,dx ,
 \qquad j_{\rm keV}=1.602176634\times10^{-16}\ \mathrm{J}.
\]
For a fixed perfectly conducting magnetic boundary, Faraday's law fixes the cut flux and the harmonic reference is orthogonal in volume to \(b\). Cut the torus along a meridian, write \(H\) as a potential gradient and integrate by parts; the potential jump multiplies the zero cut flux of \(b\). Thus the magnetic energy is exactly the energy of \(H\) plus that of \(b\). In a passive collisionless system prepared with \(E=0,B=H\), the total initial charged kinetic stock supplies an upper bound on \({\cal U}\) at all subsequent times. At this loading it is below 94 keV per pair, including the relativistic correction for both electrons. An additional 6 keV per pair of net input through the short observation window therefore fits the 100 keV example. Sources, accessible rest-energy release, work by circuits and energy returned by material must be booked if present. A trapped and reusable electromagnetic inventory still counts toward \({\cal U}\) when actually available. Its per-cycle electrical debit is a different measurement. [Flux-matched energy identity](shaped-wall-finite-pulse-virial.md) · [Initial thermal energy](shaped-wall-coupled-collisional-burn.md) · [Hodge decomposition in a bounded domain](https://www2.math.upenn.edu/~deturck/Hodge1.pdf)

## How much of the launch must be steered?

For species mass \(m\) use \(s=\sqrt{\Theta/m}\) in SI, \(y=p/(ms)\), and \(\alpha=\Theta/(mc^2)\). Define a test cohort by \(|y|\le4\) and \(|y_\perp|\ge0.4\), projecting onto the plane perpendicular to the initial toroidal direction. Its initial velocity projection has magnitude at least \(s(0.4)/\sqrt{1+16\alpha}\), exceeding \(0.399s\) for either ion and \(0.327s\) for electrons.

The unnormalized Jüttner density in \(y\) dominates \(\exp(-|y|^2/2)\). In \(x=K/\Theta\), its normalization divided by the Gaussian normalization is the expectation of \((1+\alpha x)\sqrt{1+\alpha x/2}\) under a gamma law of shape \(3/2\) and unit scale. The square-root tangent bounds this expectation by \(Z=1+15\alpha/8+15\alpha^2/16\), at most 1.0001 for the ions and 1.06 for electrons. A standard three-dimensional Gaussian has transverse radius at least 0.4 with probability \(e^{-0.08}\ge0.92\). Its probability outside radius 4 is at most \(\sqrt{2/\pi}(4+1/4)e^{-8}<0.002\), by radial integration by parts. The initial cohort therefore contains at least \(0.918/Z\) of each species. The tagged density anywhere in phase space is bounded above by \(\sup n_s(x)/(2\pi m\Theta)^{3/2}\).

Use length \(L=30\ell\le3\times10^{-7}\) m and species flight time \(\tau=L/s\). Stop each tagged particle on its first wall encounter, its first interruption, a change in momentum of \(0.5ms\) from launch, or at \(\tau\). Up to stopping, \(|p|\le4.5ms\). Phase-volume preservation and the volume of this momentum ball imply that the active cohort has spatial density at most
\[
   \frac{4\pi(4.5)^3}{3(2\pi)^{3/2}}\sup n_s(x)<24.3\sup n_s(x).
\]
This estimate concerns only particles which have not yet stopped. The density of the plasma or of previously reflected particles may be much higher.

Normalize time to \(u=t/\tau\) and use an impulse cost per tagged path,
\[
 I=\left(\frac{|q|\tau}{ms}\right)^2\int_0^1
   {\bf1}_{\rm active}|E+v\times b|^2\,du .
\]
Extend \(I\) by zero to initial particles outside the test cohort. The inequality \(|E+v\times b|^2\le(1+|v|^2/c^2)(|E|^2+c^2|b|^2)\) follows by Cauchy–Schwarz. For the stopped particles the first factor is below \(1.001\) for D and T, and \(1.61\) for electrons. Fubini and the active-density bound give a mean over the **original** species inventory of at most
\[
 \mathbb E I\ \le\ k\,24.3
  \left(\frac{L}{15000\ {\rm V}}\right)^2
   \frac{2 n_0 j_{\rm keV}}{\epsilon_0}\,{\cal U}
 \ \le\ k(0.00001761){\cal U},\qquad
 k=1.001\ \hbox{or}\ 1.61 .
\]
In particular the bound is unchanged if the same hot preparation occupies only the marked core. The ratio of the density ceiling to the number of tagged particles scales as \(n_0/N_0\) for each species, and the allowed field energy is proportional to \(N_0\). The use of the total loaded inventory and the localization of the actual fields are both essential.

## The cost of an orbit that avoids contact

The guide alone contributes normalized impulse at most \(g=4.5|q|\tau\sup|H|/m\), below 0.001 for either fuel and 0.025 for electrons. If a path stops at the momentum threshold, Cauchy–Schwarz gives \(0.5\le g+\sqrt I\), so \(I>0.225\). Otherwise a surviving, uninterrupted path runs to \(u=1\). The velocity map \(p\mapsto v\) has Lipschitz constant \(1/m\). Two integrations in time bound the norm of the displacement error from its initial tangent line, divided by \(L\), by
\[
  g/2+\sqrt{I/3}.
\]
The factor \(1/3\) is the integral of \((1-u)^2\). On a path remaining inside the torus, transverse displacement projected along its initial transverse direction is at most \(2a\) plus the correction from the toroidal curvature. Its total length is at most \(4.5L\). The N-262 Cartesian projection identity bounds that correction by \((4.5L)^2/[2(R-a-4.5L)]\), so the normalized projected displacement is less than 0.144. Consequently every uninterrupted missed ion in the cohort costs \(I\ge0.185\); a missed electron costs \(I\ge0.085\). The momentum-stopping case satisfies both lower bounds as well.

Writing \(h_s\) for the actual first-contact fraction and \(d_s\) for the fraction interrupted before completing its unaltered flight, Markov's inequality now yields
\[
\begin{aligned}
 0.185(0.918/1.0001-h_s-d_s)&\le1.001(0.00001761){\cal U} &&(\mathrm D,\mathrm T),\\
 0.085(0.918/1.06-h_s-d_s)&\le1.61(0.00001761){\cal U} &&(e).
\end{aligned}
\]
At \({\cal U}\le100\) keV, contacts plus interruptions exceed 90% of each fuel species and 83% of the electrons. For collisionless evolution these are first contacts; if an independent finite-rate model changes up to 2% of launch trajectories, for example, the assured contact fractions become 88% and 81%. To hold contacts plus interruptions below one half requires \({\cal U}>4300\) keV for a fuel species or \({\cal U}>1000\) keV for electrons. This argument uses neither a pointwise electric-field cap nor a pointwise cap on the magnetic perturbation. It also quantifies a limitation on the obstruction: independent electromagnetic energy can alter the incidence, and changing the launch distribution can change the cohort itself. [Compiled measure and numerical bounds](../../PlasmaLean/Design/MaxwellFirstContact.lean)

First contact is an operational loss for an absorbing wall. A reflecting wall can return both the particle and its energy. Nuclear interactions, diffuse reflection, thermal accommodation and the ability of a material to survive the incident flux need the appropriate transport and material response. The estimates establish no all-scale impossibility for the shaped-wall family.

[The full-Maxwell fuel-loss test](shaped-wall-maxwell-fuel-exclusion.md) resolves the flux and fuel ledgers together on the explicit high-repeat branch.
