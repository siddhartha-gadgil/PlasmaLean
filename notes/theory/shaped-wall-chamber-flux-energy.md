# How much of the shaped vessel can have constant total boundary pressure?

| Field | Value |
|---|---|
| ID | N-304 |
| Kind | Weak equilibrium obstruction and finite-pulse energy estimate |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-253 for the cut convention, N-258 for charged nuclear energy, N-275 and N-285 for the finite pulse, N-293 for the vessel geometry, N-302 for the proposed chambers |
| Produces | A bound on the volume occupied by constant-traction chambers at prescribed toroidal flux, its signed wall-work correction, and a finite-pulse energy exclusion |
| Status | Lean proves the affine stress identity from the directional balances, the integral inequalities on the same measure, and the energy and time estimates. The physical reduction and model inputs are given below. |
| Last updated | 11 December 2026 |

At the original cut flux, a whole-vessel equilibrium made of chambers with constant total pressure on each magnetic boundary component needs more than **14.91 MJ of magnetic energy per cubic metre**. At a whole-vessel RMS limit of 5.2 T, these chambers can occupy less than **22.745% of the vessel**, even when all exterior fields are free. The RMS ceiling is a comparison operating point. The finite-pulse test below uses a separate energy budget. [Candidate on the two original marks](shaped-wall-marked-pressure-collar.md) · [Cut-flux inventory](shaped-wall-magnet-cycle-budget.md) · [Lean proofs](../../PlasmaLean/Design/ChamberFluxEnergy.lean)

## A boundary measurement determines horizontal magnetic stress

Use laboratory coordinates \(x,y,z\), with \(z\) along the torus axis. Let \(V\) be true vessel volume and \(A\) a union of disjoint chambers. Suppose the static scalar MHD stress \(\sigma=(p+|B|^2/(2\mu))I-B\otimes B/\mu\) is divergence free in each chamber. Its field is tangent and its boundary traction is \(q n\), where \(q\) is total pressure in Pa. Weak fields need integrable stress and the stated normal traces. Put \(H_A=V^{-1}\int_A(B_x^2+B_y^2)\) and \(W_A=V^{-1}\int_A |B|^2\), in T². Testing each chamber against \(X=(-x,-y,2z)\) gives
\[
 3H_A=2W_A+\mu D,\qquad D=V^{-1}\sum_i\int_{\partial A_i}q X\cdot n\,dS.
\]
The gas pressure term vanishes because \(X\) has zero divergence. Constant \(q\) on each closed boundary component gives \(D=0\), even when the constants differ. For varying loads subtract a constant on each component before bounding the integral. Each absolute contribution is at most \(\sup|q-c|\,V^{-1}\int|X\cdot n|\). This includes the distributional static equilibrium proposed for the shaped wall. [Boundary-preserving weak equilibria, §9](https://arxiv.org/html/2501.13632v1#S9)

## Optimizing over all flux shares

Write \(F=|2\pi R_{\min}\Phi|/V\) in tesla, where \(\Phi\) is signed toroidal flux on a meridional cut. Solenoidality and wall tangency make the cut independent of azimuth. Thus \(F=|\int v\,d\nu|\) for \(v=(R_{\min}/R)B_\phi\) and \(\nu=dV/V\). Pointwise \(v^2\le B_x^2+B_y^2\). These identities use the volume Jacobian \(R\) of the bent vessel. Set \(f=\nu(A)\), \(W=\int |B|^2\,d\nu\). For \(d\ge\max(\mu D,0)\), Cauchy–Schwarz on the two parts gives
\[
 F\le\sqrt{(2f/3)(W_A+d/2)}+\sqrt{(1-f)(W-W_A)},\qquad
 F^2\le(1-f/3)(W+d/2).
\]
The two square roots use the actual shares of the same field energy. The exterior can carry an arbitrary share of the cut flux. The Lean integral theorem uses functions on a probability measure and a measurable chamber union. [Physical cut reduction](shaped-wall-transverse-virial.md)

Take \(F\ge4.999\) T and \(0<\mu\le1.257\,10^{-6}\) H/m. For \(D=0\) the marked fractions below refer to the **entire enclosed solid torus** at sufficiently weak accepted shaping. The two limiting minor radii are 0.47277759 and 0.52164217 in bore units. [Marked radii](../reasoning/2026-12-10-shaped-wall-equilibrium/fixed-shell-rank.md) · [Vessel volume enclosure](shaped-wall-dilute-launch-pressure.md)

| Constant-traction region | Minimum fraction used | Whole-vessel RMS field | Stored magnetic energy per vessel m³ |
|---|---:|---:|---:|
| Inside the inner mark | 0.22 | >5.193 T | >10.7269 MJ |
| Inside the outer mark | 0.27 | >5.240 T | >10.9234 MJ |
| Entire vessel | 1 | >6.122 T | >14.91 MJ |

The annulus **between** the marks occupies about 4.86% of the vessel in the limit. That chamber alone falls below the 22.745% cutoff. For a whole vessel limited to 5.2 T RMS, a varying load requires \(D>16.61\) MPa. This is a signed, geometry-weighted moment of total traction. The factor \(X\cdot n\) can be large at high aspect ratio. A local pressure oscillation requires a separate geometric estimate. An internal mechanical support also contributes through its measured work.

## Can charged fusion energy pay for the field during the gate?

Use the N-275 closed, specular, conducting vessel and its accepted binary reaction kernel. Let \(S\) be initial tritium stock divided by \(V\). The 0.75-bore loading support and vessel radius bound give \(S\le(0.75/0.99966)^2(5\,10^{19})<2.815\,10^{19}\ \mathrm m^{-3}\). Tritium is consumed and receives no feed. Require \(n_D\le1.01(5\,10^{19})\ \mathrm m^{-3}\) wherever \(n_T>0\) throughout the scored interval. One can instead measure the integrated event-rate bound below directly. For the original sufficiently dilated launch the uniform comparison with homogeneous states, each with nonincreasing D count, gives the density ceiling. A modified preparation needs its own rate bound. [Pulse and continuation hypotheses](shaped-wall-causal-burn.md)

The kernel ceiling \(1.8\,10^{-21}\ \mathrm{m^3/s}\) bounds the number of events per unit vessel volume per second by \(0.0909S\). The accepted incident energies and conditionally isotropic CM emission give at most 4110 keV per event to charged nonrest energy in the mean. Count all born alphas. Electric work transfers energy between fields and particles. Stationary perfect conduction, elastic reflection and energy-conserving relaxation supply no positive work. Neutrons free-stream and return no energy to charges during the credited gate. If \(E_0\) bounds initial nonrest energy plus external supply in MJ/m³, magnetic energy by time \(t\) is at most \(E_0+1.686\,t\) MJ/m³. This allows losses. [Reaction model and energy acceptance](shaped-wall-reactive-field-slew.md) · [Finite-pulse operating point](shaped-wall-protected-pulse-performance.md)

For \(E_0\le12\) MJ/m³ the budget reaches at most **14.529 MJ/m³** at 1.5 s. At no time in the pulse can the retained flux and whole-vessel constant-traction construction coexist on this budget. If the same input bounds are extended in time, the earliest possible instant is later than 1.72 s. At \(E_0\le10.465\) MJ/m³ the corresponding floors are 0.155 s inside the inner mark, 0.271 s inside the outer mark, and 2.63 s for the full vessel. For scale, a field initially everywhere at most 5.01 T with \(\mu\ge1.25\,10^{-6}\) H/m costs at most 10.041 MJ/m³. The specified dilute charged stock fits in the remaining 0.424 MJ/m³ at zero initial electric field using the 91.7 keV hot-pair ceiling. An independently energized trial field, material work, or prompt neutron feedback changes this ledger. Distributed three-dimensional plasma carrying variable boundary pressure remains possible under these tests.
