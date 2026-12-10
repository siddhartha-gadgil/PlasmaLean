# A pressure-bearing magnetic surface inside the original shaped wall

| Field | Value |
| --- | --- |
| ID | N-236 |
| Kind | Candidate construction, quantitative obstruction and stability test |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 for the analytic magnetic surfaces and their twist, N-234 and N-235 for pressure matching |
| Dependency requirement | Fix one of the two marked tori and the original vessel. The positive construction allows separately supported currents between the plasma and the vessel. The plasma has constant scalar pressure, a free current sheet at its edge, and a harmonic field in its interior. |
| Produces | A positive-pressure continuum equilibrium with the original wall drive, an error floor when the intervening shell must be vacuum throughout, and tests of a finite winding and of free-interface stability |
| Difficulty | Stability of the free sheet, smooth kinetic realization, finite-time transport and source engineering on the same geometry |
| Status | The KAM, vacuum continuation, winding placement and physical trace asymptotics are manuscript proofs. Interval arithmetic checks the limiting coefficients. Lean verifies the trace, pressure and current estimates under their stated hypotheses. |
| Last updated | 10 December 2026 |

**A positive pressure step is possible inside the original vessel with zero net toroidal plasma current.** Use the original outer magnetic torus as the edge of the plasma and place a mechanically supported winding in the intervening vacuum. The interior harmonic guide and its two target windings are retained, with the outer target understood on the plasma side. The original guide circulation at the vessel wall is retained as well. At fixed interior field strength the proof gives a positive-measure set of pressure jumps in every sufficiently small interval starting at zero. It gives no numerical lower bound on accessible plasma beta. [Surface construction](../reasoning/2026-12-10-shaped-wall-equilibrium/moving-sheet-extension.md) · [Original-wall winding](../reasoning/2026-12-10-shaped-wall-equilibrium/original-wall-winding.md)

### Why a source-free shell fails

In the solid core the harmonic field has one period. In the annulus from the pressure surface to the material wall it has two. Let the fields be \(cH\) inside and \(aH+bK\) outside. In the absence of an independently supported winding, the difference in squared strengths belongs to the span of the three fixed surface functions \(S=(|H|^2,H\cdot K,|K|^2)\). Let \(E\) be the best peak mismatch in **pressure units**, with all three period amplitudes free. Set \(P=2\mu_0\Delta p\), write \(m\) for the angle means of the three functions, and let \(M\) contain three of their nonconstant cosine coefficients. The modes use twice the cosine on probability-normalized angle space. The signed test with weights \(m M^{-1}\) annihilates all three trace functions while its mean is one. This gives

\[
 |\Delta p|\le \bigl(1+2\|mM^{-1}\|_1\bigr)E .
\]

This excludes an exact fit even if the drive amplitudes depend on wall shaping and grow without bound. The choice \(b=0\) supplies a trial field for an upper bound. In the original dimensionless packet convention, for sufficiently small positive shaping \(\epsilon\) and a nonzero requested jump, the measured bounds are

| Single pressure sheet with vacuum up to the original wall | Lower bound for \(E/(\epsilon\lvert\Delta p\rvert)\) | Upper bound |
| --- | ---: | ---: |
| Inner marked torus | 330 | 1,675,558 |
| Outer marked torus | 843 | 3,684,134 |

For both rows the lower certificate combines the helicities \((1,13),(2,8),(2,22)\). To reproduce it, express the limiting mean row \((1,0,A^{-2})\) in the three first-variation rows using Cramer's rule. Each physical row includes its signed potential coefficient evaluated at radius \(A\). The reciprocal of twice the sum of the absolute dual weights bounds the limiting ratio from below. Twice the sum of the absolute longitudinal derivatives of the whole potential packet bounds it from above. The replay encloses these quantities by strict rational inequalities. Convergence of the physical rows gives the displayed integers eventually. The amplitude threshold is existential. The separately reported inner-to-middle annulus estimate assumes a proportional guide on its inner side and does not by itself give a two-sheet minimax estimate. [Vacuum shell proof](../reasoning/2026-12-10-shaped-wall-equilibrium/invariant-torus-sheet.md) · [Rational checker and optional mode search](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/shell_pressure_rank.py) · [Lean integral and dual estimates](../../PlasmaLean/Theory/Equilibrium/SheetPressureModes.lean)

There is also a period-independent geometric restriction on a **proportional** pair of traces on the whole boundary of a bounded Euclidean vacuum core. If \(V\) is its volume and \(P_+=\int [(x-o)\cdot n]_+dA\), an affine stress test and the maximum principle give the pressure error floor \(|\Delta p|V/(P_+-V)\). The proof allows nonconvex walls. Its geometric inputs include scalar Gauss flux and the measured normal Maxwell traction. [Lean virial and maximum-principle result](../../PlasmaLean/Theory/Equilibrium/ClosedSurfaceStrength.lean)

### How changing the exterior field supplies the pressure

On the original invariant surface, the interior trace \(\alpha=H^\flat\) is closed and has zero meridional period. In physical linearizing angles write \(G\omega=\alpha=a+du\), with \(G\) the induced metric and \(a\) constant. The pressure-jump equation is the energy equation of an auxiliary Hamiltonian on the cotangent bundle. Taking the action along the ray \(t a\) preserves the zero meridional period exactly. The action-parameter version of KAM theory and the bounded-type frequency at the seed give smooth closed analytic traces at a positive-measure set of small positive actions. Each trace extends into an exterior vacuum collar by analytic harmonic continuation. An independent closed trial form \(\alpha+t a\), followed by a periodic correction, gives the pressure law

\[
 2\mu_0\Delta p
   =2t\,\omega\cdot a+t^2\langle a^TG^{-1}a\rangle+O(t^3).
\]

Exact traces with the same periods have the same pressure jump. Their difference is exact and vanishes at an extremum of its periodic primitive. The cubic error estimate uses the same comparison with the corrected trial. [Proof and analytic prerequisites](../reasoning/2026-12-10-shaped-wall-equilibrium/moving-sheet-extension.md) · [Lean pressure comparisons](../../PlasmaLean/Theory/Equilibrium/SheetAction.lean) · [Eliasson, Fayad and Krikorian, Corollaries 4.3–4.4 and §7.1](https://arxiv.org/pdf/1311.7334) · [Enciso, Luque and Peralta-Salas](https://ems.press/journals/jems/articles/13816001)

If the interior field amplitude is adjustable, one such sheet gives every positive **dimensional** pressure by multiplying both fields by \(\sqrt{p_{\rm target}/p}\). The embedded zero-current transform contract survives on the identical plasma-side surfaces. This operation fixes beta and changes the guide strength, so achieving a specified pressure and a separately specified 5 T field still requires a sheet at the corresponding beta. [Lean rescaling and fixed-reference theorems](../../PlasmaLean/Design/ShapedWallSheet.lean)

The local extension can be joined to the original drive by matching normal flux in an annular Neumann problem. The tangential jump is supplied by an impressed winding at positive clearance from the plasma. With the original guide normalization it carries zero net toroidal current and returns \(|t\Gamma|/\mu_0\) net poloidal ampere-turns, where \(\Gamma\) is the original longitudinal circulation. A second winding can restore the entire original field in an open collar of the material wall. Supported volume currents of positive thickness give the same fields off their supports. The conductor and its mechanical reactions are additional parts of this assembly, situated **inside the vessel and outside the plasma**. [Fields, current budgets and placement](../reasoning/2026-12-10-shaped-wall-equilibrium/original-wall-winding.md)

Finite closed contour coils approximate these supported currents. At distance at least \(d>0\) from a winding surface of area \(A\), the sheet-to-coil field error is at most \(\Delta A/(4\pi d^3)\) for a current-potential step \(\Delta\) in magnetic-circulation units. Add the allowances for two surfaces. If the common error field at the plasma sheet has norm at most \(e\), the change in the full magnetic force per area on that sheet and the magnitude of the scalar total-pressure error are each at most \(e\,|B_+-B_-|/\mu_0\). Indeed the sheet current is unchanged, the added force is \(K_\Sigma\times\delta B\), and the quadratic field errors on the two sides cancel. These are estimates at fixed plasma current and geometry. When the vacuum around the wires connects the plasma to the wall collar, unique continuation excludes simultaneous exact recovery of the full wall field and the positive pressure jump of this branch. [Contour error and unique continuation](../reasoning/2026-12-10-shaped-wall-equilibrium/original-wall-winding.md) · [Lean field-to-force estimate](../../PlasmaLean/Theory/Equilibrium/WindingError.lean)

### What remains for a finite pulse

The two magnetic traces must align somewhere on **each** closed meridian on which the core magnetic potential is constant. The zero meridional circulation of the exterior trace forces this by the mean-value theorem. At alignment, the normal derivative of exterior minus interior total pressure, in the outward direction, equals twice the pressure jump times the signed normal curvature of the common unit field line. This identifies a specific geometric test for the free interface. Alignment alone gives no instability verdict. Frozen-coefficient and short-time well-posedness criteria also leave the project's finite-beta stability requirement to be proved. [Alignment and curvature](../reasoning/2026-12-10-shaped-wall-equilibrium/sheet-alignment.md) · [Trakhinin, non-elliptic interface symbol](https://www.aimsciences.org/article/doi/10.3934/cpaa.2016.15.1371)

The construction supplies a static pressure discontinuity in weak ideal MHD. A finite-duration burn still needs a kinetic layer that carries the current, a stability bound for the allowed displacements and circuitry, and species-resolved energy and particle losses that fit the pulse budget. In particular the pressure and winding surfaces alone give no confinement time. [Kinetic sheet test](../reasoning/2026-12-10-shaped-wall-equilibrium/kinetic-interface.md) · [Operational finite-pulse criteria and literature](../reasoning/2026-12-10-finite-thermal-transport/README.md)
