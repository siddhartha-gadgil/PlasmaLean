# How fast must a pressure-supporting magnetic field change during the burn?

| Field | Value |
| --- | --- |
| ID | N-297 |
| Kind | Two-time force-balance obstruction, current-carrying kinetic launch and inductive field measurement |
| Addresses | G-1, G-2, G-4, G-7, G-8, Q-39 |
| Depends on | N-258 for the reacting hot state, N-275 and N-284 for fixed-time local comparison, N-285 for the burn clock, N-288 for the compact displacement, N-291 for the distinction between equilibrium and momentum storage |
| Dependency requirement | Both trial equilibria use the same physical bore and pressure observations. The kinetic application uses the specified D–T reaction with isotropic conditional centre-of-momentum emission, common energy-matching relaxation and a macroscopically varying loading. The induction estimates also apply to independently measured endpoint fields, pressures and electric data. |
| Produces | A lower bound on the fixed-clock core pressure, exclusion of two static snapshots near a slowly responding preloaded field, and a length or electric-field requirement for driving a replacement through the burn |
| Status | Lean checks parity of the initial load, the temperature and pressure implications, the two-snapshot contradiction, the integrated weak Faraday law, magnetic polarization and the SI bounds. The physical velocity-moment reductions, shaped test and local PDE comparison are analytic. The sufficient comparison scale is unevaluated. |
| Last updated | 10 December 2026 |

A current-carrying field can support a pressure drop at ignition and still fail during a short burn. In the specified closed D–T kinetic model the charged core pressure exceeds **637 kPa at 1.5 s**, up from **480.653 kPa** at launch. The nonreacting cold gas remains at its own initial pressure in the local reference evolution. Two static equilibria fitting these observations must differ by **over 7.4 mT RMS**, even if the initial field already carries the entire required plasma current. If the actual magnetic field changes by at most 1 mT, a pair of static fields cannot fit both endpoints to within 3.2 mT each. The bore test permits independent errors of 11 kPa on all four pressure readings. [Lean proofs](../../PlasmaLean/Design/ReactiveFieldSlew.lean) · [Fixed-clock operating point](shaped-wall-protected-pulse-performance.md)

## A lower pressure bound at the predeclared time

Write \(b\) for pairs burned per initial pair and \(U\) for total charged kinetic energy in keV per initial pair in the homogeneous hot model. The count is \(4-b\) in the same normalization. Use 15 keV D and T at \(n_0=5\times10^{19}\) m⁻³ each, twice as many electrons, and initially no ash. Count all born alphas, including the unrelaxed population. The binary channel has the original **isotropic conditional CM emission law**. Its mean charged energy increment is at least 3020 keV and at most 4110 keV. Internal relaxation conserves charged energy. The launch has \(90\le U(0)<91.7\), so

\[
 90+3020b\le U\le91.7+4110b,\qquad
 1.5(4-b)\theta\le U .
\]

Here \(\theta\) is the temperature of the matched Jüttner target. Define \(D=\sum_s\int(K_s-p\cdot v_s/2)f_s/n_0\), including the keV conversion. The actual half trace is \(U-D\) and always exceeds or equals \(U/2\). For a thermal draw of mass-energy \(m\), its mean defect is bounded by \(15\theta^2/(8m-6\theta)\) in the range below. For an unrelaxed alpha born in the homogeneous model it is at most 6.1 keV per birth. Integrating the explicit unit-rate relaxation formula, with the negative fuel sinks dropped, bounds the total defect by \(2D_e+(2+b_*)D_i+6.1b\) whenever \(b\le b_*\). Here \(D_e,D_i\) bound the initial and all prior thermal draws of the corresponding electron and ion species. This includes both initially present ions, and uses \(b_*\) as an upper bound on the thermal gain count of alphas. [Relativistic half trace, kinematics and thermal defect](shaped-wall-coupled-collisional-burn.md)

| Current burn at 1.5 s | Prior target temperature ceiling | Total defect bound | Lower bound used for \(U-D\), keV |
| --- | ---: | ---: | ---: |
| \(b\le0.02\) | 30 keV | 7.1 keV | \(90+3020(0.0121)-7.1\) |
| \(0.02<b\le0.04\) | 44 keV | 16 keV | \(90+3020(0.02)-16\) |
| \(0.04<b\le0.05\) | 62 keV | 32 keV | \(90+3020(0.04)-32\) |
| \(b>0.05\) | Unneeded | \(D\le U/2\) | \((90+3020(0.05))/2\) |

The smallest electron cap in the table is 3.47 keV at 30 keV. The two higher electron caps are 7.62 and 15.6 keV. A common ion cap of 0.005 keV suffices. Monotone consumption makes each temperature ceiling valid throughout the earlier history. N-285 gives \(b(1.5)\ge0.0121\). Multiplying the last column by \((2/3)n_0(1.602176634\times10^{-16})\) gives over 637 kPa in all four cases. The argument allows an early crossing of the four-percent gate.

## Load a real current at ignition

Take any smooth, bounded, solenoidal magnetic template \(B_*(x/\ell)\) in the bore. A smooth template has \(J_0=\operatorname{curl}B_0/\mu_0=O(1/\ell)\) in physical coordinates. An initially even momentum distribution would give zero kinetic current. The following explicit adjustment supplies that Ampère current. In the material rest frame let \(p\) denote physical momentum and choose a smooth, nonnegative radial function \(k(|p|)\) supported on a compact momentum ball with a nonempty region of positivity. Add \(g(x)\cdot p\,k(|p|)\) to the deuteron phase density and subtract it from the electron phase density. All species number densities, individual energies and every entry of each uncentered kinetic stress remain exactly the same by parity. Total momentum density stays zero because the opposite changes cancel at each momentum. Hence the total stress is also unchanged in the rest frame of the combined gas.

The resulting current is \(e(c_D+c_e)g(x)\), where \(c_s=(1/3)\int(v_s\cdot p)k\,d^3p>0\). Choose \(g=J_0/[e(c_D+c_e)]\). The original D and electron spectra have a uniform positive lower bound on the chosen momentum compact set for the hot/cold mixtures at fixed template. Positivity therefore holds for sufficiently large \(\ell\). Neutrality, \(E(0)=0\), and the initial electric time derivative from Ampère's law are consistent. Specularity at a material wall additionally requires a compatible trace, for instance by using a current vanishing in its neighborhood. Only the compact interior causal neighborhoods are needed in the exclusion below. This construction realizes the source current of a proposed initial equilibrium. Spatial force balance for its supplied \(B_0,p_0\) remains an independent test. In a straight axial cylinder the exact example \(B_z(r)^2=B_i^2+2\mu_0(p_i-p_0(r))\) supplies that test, including a nonzero azimuthal current when \(p_0'\ne0\). [Static pressure-bearing cylinder](shaped-wall-isobaric-causal-burn.md)

To compare a finite pulse in the shaped vessel, freeze both the initial gas mixture and this arbitrary magnetic template at each observation point. The homogeneous reference has \(E=0\) and constant \(B=B_0(x)\). Rotation in momentum space annihilates its radial distributions. The homogeneous hot reaction and cold stationary solutions are consequently independent of the direction and magnitude of the local constant field. On each fixed physical backward cone the initial field variation and the added current-carrying part of the spectra are \(O(1/\ell)\) in the weighted local norms of N-275. Uniform template smoothness, a compact range of field values and the fixed observation time allow the same perturbation estimate about that family of homogeneous solutions. Magnetic divergence can be preserved when localizing data by cutting off a vector potential for the field difference. The odd changes preserve charge pointwise and thus leave the initial electric constraint intact.

This gives \(B(t,x)-B_0(x)=O(1/\ell)\) in the tested bore and an \(O(1/\ell)\) error in each protected plateau pressure. The kinetic stress is isotropic in the limiting frozen model. Taking its scalar trace in the actual solution changes the tested observations by the stated error. These are interior conclusions about any regular history with this local evolution; the same local construction gives solutions on the union of those causal cones. Global boundary compatibility, fixed transform throughout the pulse and a numerical sufficient scale for a proposed current-bearing wall still require their own proofs. The earlier theorem of Luk and Strain concerns relativistic Vlasov–Maxwell without the chosen reactive mixture. The local comparison here uses the explicit smooth collision and source estimates of N-275. [Local construction](shaped-wall-causal-burn.md) · [Weighted point and moment bounds](shaped-wall-slow-profile-transport.md) · [Luk and Strain](https://arxiv.org/abs/1406.0169)

## Subtract the stress of the preloaded field

Take the compact displacement \(X\) of N-288, supported up to minor radius \(0.99\ell\), with positive divergence in the hot disk and negative divergence on the cold annulus. Let \(V_c\) be its original bore volume. If desired mollify the displacement in physical Cartesian space by a nonnegative radial kernel supported in a ball of radius \(0.005\ell\). Divergence and the matrix \(A=(\mathrm{div}X)I-2\mathrm{sym}\,\nabla X\) commute with convolution. The two signed divergence parts retain equal total weights \(\alpha V_c\), with \(\alpha>0.277\), since their enlarged supports are still disjoint. The positive part lies within \(0.529\ell\) and the negative part at or beyond \(0.795\ell\). At \(\ell\ge4\times10^{10}\) m both stay causally within the original plateaus through 1.5 s. The support of the test remains inside the shaped wall. The field inner product integrates over that enlarged support with measure \(dx/V_c\). Keep this normalization when reporting RMS values. The operator norm satisfies \(\|A\|\le1.000001\). [Physical volume, weights and operator](shaped-wall-burn-equilibrium-distance.md)

At either equilibrium endpoint \(j=0,1\), the inner weak MHD stress test gives \(2\mu_0\alpha g_j+\langle B_j,A B_j\rangle=0\), where \(g_j\) is the positive weighted hot-minus-cold pressure contrast. No section flux, exterior traction, plasma current or harmonic comparison field appears. For a trial equilibrium allow 1 kPa modeling error plus 10 kPa observation error on each of the four readings. The fixed-clock result and unchanged reference cold pressure give \(g_1-g_0\ge112000\) Pa. With \(\mu_0\ge1.25\times10^{-6}\) in SI,

\[
 \langle B_0,A B_0\rangle-\langle B_1,A B_1\rangle
       =2\mu_0\alpha(g_1-g_0)\ge0.07756\ {\rm T}^2 .
\]

If \(\|B_0\|\le5.2\) T, Cauchy–Schwarz bounds the left side by \(1.000001(10.4d+d^2)\), \(d=\|B_1-B_0\|\). Thus \(d>7.4\) mT. The triangle inequality rules out simultaneous 3.2 mT fits to a kinetic history whose field changes by at most 1 mT. This excludes any sufficiently slowly varying current preload of the type above, even if it passed the static equation at ignition and the two sets of trial wall currents are unrestricted. The proof also works directly from the endpoint pressure observations without any kinetic source model.

The Lean theorem `no_preloaded_robust_design` applies this test to the project’s finite-pulse design contract. It uses a single admissible operating state whose realized pulse supplies all four pressure readings and both field comparisons. Establishing the 1 mT bound for a specified three-dimensional current preload at a particular dilation remains an analytic input.

**Can the coils simply increase the amplitude of the original field?** For a fixed meridional cut with its rim on the stationary perfectly conducting wall, Faraday’s law conserves its signed flux \(\Phi\). Suppose this flux is nonzero, the two endpoint fields pass the pressure tests, and the initial bore norm is at most 5.2 T. For every real amplitude \(a\), put \(R=B_1-aB_0\). The theorem `amplitude_fit_price` gives

\[
  0.0074\ {\rm T}<\|R\|_{\rm bore}
          +(5.2\ {\rm T})\left|\frac{\Phi(R)}{\Phi(B_0)}\right| .
\]

Indeed the signed flux ratio equals \(1-a\), and the bore difference is \(R+(a-1)B_0\). Pure rescaling is excluded for every initial current distribution under these hypotheses. If the residual carries at most one part in a thousand of the original cut flux, it must exceed **2.2 mT** in the bore. This conclusion needs neither a bound on the drive nor an estimate of the spatial derivatives of the new field. [Conducting cut-flux law](shaped-wall-cross-section-flux.md)

## The electric field that could change the result

For two fields connected by the actual induction law set \(K=\int_0^T E(t)\,dt\), and put \(F=B_0+B_1\). Compact support, symmetry of \(A\), and weak Faraday induction give

\[
 \langle B_0,A B_0\rangle-\langle B_1,A B_1\rangle
   = \langle \operatorname{curl}(AF),K\rangle .
\]

This identity tests physical endpoints that must belong to the same Maxwell history. Two independently fitted static reconstructions only obey it if their change has an appropriate induction history. Write \(C_F=\ell\|\operatorname{curl}(AF)\|\) in tesla and \(\bar E=T^{-1}\int_0^T\|E(t)\|\,dt\) in V/m. A necessary condition is **\(0.07756\ell\le T\bar E C_F\)** in SI. It permits a time-dependent electric drive, evolving pressure in the transition, arbitrary coil currents, and temporal variation on any scale.

For explicit measurement bounds suppose each proposed endpoint has \(\|B_j\|\le5.2\) T and \(\ell\|\nabla B_j\|\le20\) T on the support, using the Frobenius norm for spatial derivatives. These are independent regularity budgets for the candidate. To price the smoothed test, take the normalized Euclidean cone kernel \((1-|x|/a)_+\) with \(a=0.00499\ell\), then convolve with a smooth radial probability kernel of radius \(0.00001\ell\). Radial integration gives \(\|\nabla\kappa\|_1\le4/a<802/\ell\). The Euclidean norm of the three directional \(L^1\) derivative bounds is at most \(\int|\nabla\kappa|\). Using the product rule and \(|\operatorname{curl}v|\le\sqrt2|\nabla v|\) gives \(C_{B_j}<6000\) T and \(C_F<12000\) T. Directly measuring this curl can improve the bounds considerably.

At the 1.5-second clock and the explicit geometric scale above, \(\bar E>172000\) V/m is required. There is also a finite upper length if the field energy is bounded. Suppose the total initial energy above rest, including the guide, plus any externally supplied energy through the gate, is at most 12 MJ per \(V_c\) in cubic metres, and the initially available tritium is at most \(3\times10^{19}\) nuclei per m³ of the same normalization. These caps suffice for the dilute preparation with the original stock and a whole-vessel guide of at most 5.2 T under the stated volume normalization. A different candidate must supply its own energy and inventory caps. Even assigning 17,600 keV to the available kinetic and electromagnetic energy per loaded T nucleus, the electric-energy ledger gives \(\|E(t)\|<4.8\times10^9\) V/m. This bounds \(\bar E\) and forces **\(\ell<1.12\times10^{15}\) m** for the endpoint derivative budgets above. Physically arriving neutrons or delivered electricity can only reduce the energy left for the interior field, provided those channels are counted consistently. This ceiling leaves a finite interval above the geometric clearance scale.

Finally, a rough endpoint can have unmeasured small-scale currents. Using only the initial test, polarization gives

\[
 0.07756\le
 2\|\operatorname{curl}(AB_0)\|\,\|K\|+\|A\|\|B_1-B_0\|^2 .
\]

For example at \(\ell\ge4\times10^{10}\) m, \(C_{B_0}\le6000\) T and \(\bar E\le1000\) V/m, **more than 277 mT RMS magnetic change** is required even with no final derivative bound. The 1 kV/m ceiling is an illustrative measured drive budget. The model permits a time-dependent kinetic pulse to store momentum, and a genuinely different reaction, heat sink or anisotropic equilibrium can change the pressure observations or the relevant force law. [Finite-time total momentum alternative](shaped-wall-mean-burn-stress.md)
