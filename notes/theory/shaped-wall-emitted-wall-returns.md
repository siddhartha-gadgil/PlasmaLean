# Counting collisions at their point of emission on the shaped wall

| Field | Value |
|---|---|
| ID | N-376 |
| Kind | Finite-pulse kinetic obstruction for spatially varying electron gains |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 shaped harmonic guide, N-275 laboratory BGK model, N-285 operating gate, N-358 boosted mass-shell measures, N-362 finite-time reflected characteristics, N-365 cold slow-flow test, N-370 opposite drifting gas layers |
| Requires | A static sufficiently weak 5 T member at a fixed minor length of at least 1 mm, zero electric field, specular reflection, and unit electron relaxation rate along the counted paths. The gain estimates require the stated local proper density, proper temperature and drift magnitude within measured portions of a 1.5 nm gas layer. |
| Produces | For arbitrary directions of the local boosts, the specified high-drift gains force mean gross incidence above 845 W/m² during the 1.5 s gate. A quantified partial-coverage version still exceeds 600 W/m². |
| Status | Manuscript phase-volume and return argument. Lean verifies the integrated positive-source comparison, the centered-interval inequality for every continuous radial decreasing density, transverse margins, Gaussian probability arithmetic, weighted physical depth, time exposure, SI power and exclusion of the native operating contract. The sufficient shaping threshold from persistence of the finite sequence of returns has no numerical evaluation. |
| Last updated | 11 December 2026 |

The opposite neutral drifts in N-370 have almost disjoint electron gains. A profile below both contributes less than 0.00007 W/m². To test a varying plasma, count each newly scattered electron at its own place and time of emission. For the source parameters below, a positive fraction of the emitted phase volume makes many transverse wall impacts. Either direction of the drift qualifies, as does any spatial and temporal change of direction. The estimate refers to the actual gains of an evolving model. N-370 constructs instantaneous layers and alone does not imply these gains persist. [Opposite-flow example](shaped-wall-opposite-bulk-drifts.md) · [Earlier common-source test](shaped-wall-magnetized-wall-refill.md)

## Count the same transport integral in the forward direction

Let \(A\) be the wall area, \(T=1.5\) s, \(G(s,x,p)\) the nonnegative normalized electron gain density including its number density, and use the electron equation \(Lf=G-f\) in seconds along the counted trajectories. The rate is one inverse second. It suffices that the loss coefficient is at most one along those trajectories and that the actual source at birth dominates the specified gain times one inverse second. Other positive sources and the initial density can be discarded for this lower bound. Let \(0<\tau_1<\tau_2<\cdots\) be the wall encounter ages from \((x,p)\) in the loss-free specular dynamics. With constant magnetic energy \(K(p)\), the gate mean gross incident power obeys
\[
 AT\bar Q\ \ge\ \int ds\,dx\,d^3p\ G(s,x,p)K(p)
       \sum_{j:\ \tau_j\le T-s} e^{-\tau_j}.
 \tag{1}
\]
One may restrict the integral and the sum to any of the transverse births and impacts being tested. To prove (1), use Duhamel's formula from the material crossing backwards. At fixed emission time, on each transverse branch ending at the \(j\)-th crossing the change of variables from birth phase volume to arrival time and boundary phase gives \(dx\,d^3p=|v\cdot n|\,dt_{\rm hit}\,dA\,d^3p_{\rm hit}\). The free magnetic flow preserves phase volume by zero divergence, including relativistic streaming. Specular reflection preserves boundary flux by orthogonality in momentum and conservation of speed. Splitting into crossing branches and using Tonelli proves (1), including the multiplicity of repeated hits. Each is counted by the declared gross incidence readout. A perfectly reflecting wall can have zero absorbed heat while this readout is large. [Boundary transport change of variables](https://arxiv.org/abs/math/0610808) · [Actual project characteristics](shaped-wall-characteristic-aperture.md)

## A source box that works for any drift direction

In each measured region suppose the gain is a boosted classical Jüttner distribution with proper electron number at least \(4\,10^{22}\) m\(^{-3}\), proper energy temperature \(0.00079\le\theta\le0.00081\) eV, and \(92500\le |w|\le93500\) m/s. A positive mixture of such gains with total weight one works by linearity. A BGK model with a unique matched gain needs its own local moments to put it in this range. These bounds include both homogeneous neutral plateaus from N-370. Neither a uniform direction nor a rate of spatial variation of the matched parameters is required.

Write \(\sigma=\sqrt{m_e\theta e_0}\), \(e_0=1.602176634\,10^{-19}\) J/eV, and \(z=p^*/\sigma\) in the rest frame. The lab density measure dominates \(0.99n^*\) times the standard three-dimensional Gaussian measure of \(z\). Indeed \(K(p^*)\le |p^*|^2/(2m_e)\); with \(y=\theta e_0/(m_ec^2)\), the proper partition function divided by the Gaussian one is at most \(1+15y/8+15y^2/16<1.000001\). The boost has Jacobian \(\Gamma(1+w\cdot p^*/E^*)>0.999\). The partition bound follows by using kinetic energy as radial variable and \(\sqrt{1+ys/2}\le1+ys/4\). [Boost and partition identities](shaped-wall-magnetized-wall-refill.md)

Use an orthonormal frame with normal and meridional components \(n,a\) agreeing with the radial and angular directions of the limiting circular cylinder. For example use the radial and angular vectors at the nearest wall footpoint in the toroidal frame, and the macroscopic toroidal direction as the third vector. Put \(\mu=m_e w/\sigma\). On the cube \(|z_i|\le4\) the lab momentum in units of \(\sigma\) differs from \(z+\mu\) by less than 0.002 in Euclidean norm. In the boost formula the error is bounded by \((\Gamma-1)|z|+|\mu|(\Gamma\sqrt{1+\theta e_0 |z|^2/(m_ec^2)}-1)\), with \(|z|^2\le48,\ |\mu|<8,\ \Gamma<1.000001\). More precisely \(|\mu|<7.94\). Require \(|z_a|\le2.5\) and \(z\cdot\hat w\ge-1.75\). Then \(|p_a|<10.5\sigma\) and \(K>0.014\) eV: the parallel momentum divided by \(m_e\) exceeds \(92500-1.752\sqrt{0.00081e_0/m_e}>71500\) m/s, while \(E/(m_ec^2)<1.000001\). These are laboratory kinetic energies per impact.

The Gaussian probability removed by these three cuts is below 0.065, independently of the boost and component frames. Mills' upper bound \(\int_a^\infty e^{-z^2/2}dz\le e^{-a^2/2}/a\), obtained by integrating \(z e^{-z^2/2}/a\), gives the three costs bounded by \(0.4(0.217)/1.75,\ 0.8(0.044)/2.5,\ 3(0.8)(0.00034)/4\). The probability of \(|z_n+\mu_n|\ge t\) is least at \(\mu_n=0\): differentiating the mass of the shifted interval leaves the difference of two Gaussian endpoint values. Its centered complement has probability at most \(C(t)=0.8(t-t^3/6+t^5/40-t^7/336+t^9/3456)\), by the fourth-order Taylor upper bound for \(e^{-z^2/2}\) and integration. No independence of these cuts is assumed.

| Depth in nm | Required \(\lvert z_n+\mu_n\rvert\) | Lower fraction of proper number emitted |
|---|---:|---:|
| 0.01 to 0.25 | 0.65 | 0.44 |
| 0.25 to 0.5 | 0.92 | 0.28 |
| 0.5 to 1 | 1.30 | 0.12 |
| 1 to 1.5 | 1.58 | 0.04 |

The last column rounds down \(0.99(1-C(t)-0.065)\). Multiplying the four shell widths by this column gives \(0.2556\) nm. A wall-normal tube has physical volume element at least \(0.99\,dA\,dd\) at these depths on sufficiently weak members at fixed minor length \(\ell\ge1\) mm. In the limiting cylinder the factor is \(1-d/\ell\); smooth convergence preserves the margin.

## Transverse turns on a fixed, sufficiently weak shaped wall

First use the circular cylinder with uniform axial field \(B_0=5\) T. For a source at depth \(d\) nm, put \(\eta=e B_0 d\,10^{-9}/\sigma\le0.075d\). The maximum outward displacement along the tangent-plane normal in one cyclotron turn is at least \((\sqrt{p_n^2+p_a^2}-|p_a|)/(e B_0)\). In each row of the table, \((t-0.002)^2-2(10.5)(0.075d)-(0.075d)^2>0.02\) for all depths up to the row's upper end. Thus the helix crosses the supporting plane, and must have hit the circular wall already. Specular reflection leaves energy, axial momentum and axial canonical angular momentum unchanged. At any wall hit,
\[
 |p_{a,\rm hit}|
 \le(1-d\,10^{-9}/\ell)|p_a|+eB_0d\,10^{-9},
 \qquad |p_{n,\rm hit}|^2>0.02\sigma^2 .
\]
This follows by equating \(r p_a+qB_0 r^2/2\) at the source and the cylinder wall and then using transverse kinetic momentum conservation in magnitude. Each subsequent inward transverse cyclotron arc returns within one period. Otherwise it would come back after a full turn to the same cross-sectional point with the same inward normal velocity while remaining inside for the immediately preceding instants, which is impossible. The full period is below \(7.2\,10^{-12}\) s for every selected momentum.

For each fixed \(\ell\ge1\) mm, use the physical N-220 family with shaping tending to zero and its growing major radius. In a translated and rotated frame at any starting wall cell, the wall and field converge uniformly on bounded travel neighborhoods to the circular cylinder and axial guide, with the wall in \(C^2\) and field in \(C^1\). This follows from the finite-mode wall recipe, growing bend radius and the one-cell elliptic estimate multiplied by the shaping amplitude. Traversing many cells preserves these uniform local bounds. On the reference cylinder the selected states have a strictly positive shortest time between successive hits: the compact set of hit states has a uniform transversal velocity and the return arcs turn smoothly. Let \(\delta_{\min}>0\) be such a lower bound. Fix \(2+\lceil1.5/\delta_{\min}\rceil\) successive impacts. The ODE and the implicit crossing time at every one of these finitely many impacts depend continuously on field, wall and launch. Between transverse impacts the cylinder arc stays strictly inside: a cyclotron circle intersecting the cross-sectional wall circle transversely cannot also touch it tangentially. Compactness of the closed source boxes, including all drift directions and bounded temperatures, gives a single sufficiently weak shaping threshold where first-hit and subsequent gap times are below \(7.4\,10^{-12}\) s, and subsequent gap times exceed \(\delta_{\min}/2\). Axial translations and rotations normalize the starting cell on the limiting cylinder; finite propagation bounds the physical neighborhoods used in the comparison. This proves that the continued itinerary extends past 0.75 s on every counted orbit. In the cylinder the box also has \(|p|<14.89\sigma\) and \(\sigma/(eB_0)<13.6\) nm. Each wall-to-wall arc stays within twice this maximum cyclotron radius of the wall, and the first arc adds at most 1.5 nm. The same finite-itinerary comparison puts the entire selected flight within 0.42 micrometres on sufficiently weak members. Thus a unit collision loss bound throughout this thicker collar suffices even if the gain measurements extend only to 1.5 nm. The threshold has no evaluated engineering value. [One-cell field control](shaped-wall-gyrotropic-wall-compatibility.md) · [Finite-time comparison on this wall family](shaped-wall-characteristic-aperture.md)

The upper gap bound now guarantees at least \(5\,10^{10}\) hits in **each** of the age intervals \((0,0.375]\) and \((0.375,0.75]\) s, including the gap crossing their common endpoint. Indeed \(5\,10^{10}\,(7.4\,10^{-12})=0.37<0.375\).

## Result at the operating gate

For the first age interval count births in \(0\le s\le1.125\) s, with survival at least \(e^{-0.375}>0.68\). For the second count births up to 0.75 s, with survival at least \(e^{-0.75}>0.47\). Realizations may change beyond these birth windows if the counted electrons retain the prescribed loss and characteristic laws. The effective number of surviving impacts per birth, integrated in birth time and divided by the gate duration, is at least \(5\,10^{10}(0.75\cdot0.68+0.5\cdot0.47)=3.725\,10^{10}\). Equation (1) yields
\[
 \bar Q\ \ge\ 0.99\,(4\,10^{22})\,(0.2556\,10^{-9})\,
       (0.014\cdot1.602\,10^{-19})\,(3.725\,10^{10})
       >845\ {\rm W/m^2}.
\]
If the gain measurements cover only a fraction \(f\) of the estimated emission, multiply the right hand side by \(f\). A sufficient precise coverage condition is that in each of the four depth bands, for **each of the two birth windows**, the measured subset occupies at least \(f\) of the product of normalized wall area, physical normal depth, and birth time. No spatial overlap of the measured subsets is required. Already \(f=0.72\) excludes the 600 W/m² cap. The native pointwise operating cap implies the same upper bound on the gate mean. At nanometre and subnanometre distances this calculation uses the stated continuum collision law and ideal specular material. Collisionless operation, altered fields, absorbing walls, and gain parameters outside the certified subsets require their own incidence calculations. In particular the result has no unrestricted small-flow hypothesis and supplies no estimate of the actual gas parameters from a wall thermometer alone. [Lean transport and power comparisons](../../PlasmaLean/Design/EmittedWallReturns.lean) · [Operating pulse](shaped-wall-protected-pulse-performance.md)
