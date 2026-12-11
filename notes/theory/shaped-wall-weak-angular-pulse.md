# A weak collisionless pulse with low wall power on the shaped vessel

| Field | Value |
|---|---|
| ID | N-379 |
| Kind | Finite-time kinetic construction in the prescribed original field |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 vessel and harmonic guide, N-350 cold radial population, N-362 reflected flow and trace measure, N-369 repaired angular law, N-373 and N-375 classical obstructions |
| Requires | A fixed weak original shape with a smooth static tangent field, arbitrary uniform physical dilation at fixed field strength, a prescribed finite duration, source-free relativistic transport with \(E=0\) and exact specular reflection |
| Produces | A genuine weak solution with the exact N-369 repaired angular wall launch and less than 597 W/m² gross charged material power through the gate. All material species temperatures stay below 100 eV. An exact 15 keV core coexists with arbitrarily small global charge, current and weak scalar-force residual. At fixed \(M_0\), the linked scaling \(M=M_0 k^2,\ L=k^5\) gives vanishing energetic incidence as well. |
| Status | Manuscript characteristic construction. Lean checks the reflection, repeated-flight estimates, pressure tuning, integrated diagnostics, explicit heat margin and directions of concentration. The scales prove existence; no device-sized realization is asserted. |
| Last updated | 11 December 2026 |

For any finite \(T>0\), including \(1.5\) s, a finite dilation of the original shaped vessel supports collisionless weak evolution of the repaired two-lobe preparation with gross wall incidence below the operating cap. At fixed angular degree one can keep the material pressure as close as desired to \(480652.9902\) Pa throughout the pulse. The construction prescribes the harmonic field. The same populations maintain an exact homogeneous 15 keV core and arbitrarily accurate whole-vessel scalar pressure. The particle current can vary after launch. Smooth classical continuation through all grazing momenta of this same angular trace is excluded on the chosen weak shape. The two conclusions use different regularity and both hold for the finite pulse. [Exact launch and classical obstruction](shaped-wall-resonant-grazing-launch.md) · [Original angular preparation](shaped-wall-rotation-orbits.md)

## The collar and the initial populations

Fix a member sufficiently weak for the N-373 obstruction. Let \(\Omega_D=D\Omega\) be its uniform physical dilation, \(H_D(x)=H(x/D)\) its harmonic guide with the original field strength, and \(W_D=\partial\Omega_D\). Fix any desired physical depth \(w\ge0\). Take \(D\) large enough for the unique nearest-normal projection and smooth signed distance on a layer wider than \(w+cT\), with additional positive clearance. Write \(n(x)\) for the outward normal at the projection. In this layer \(\|\nabla n\|\le C_n/D\), \(\|H_D\|\le B_*\), and \(|H_D\cdot n|\le C_H\operatorname{dist}(x,W_D)/D\), since the guide is tangent at the material. The constants come from a fixed tubular neighborhood of the reference vessel. A backward path from depth at most \(w\), through any number of reflections during the gate, travels at most \(cT\). Its entire history is in the enlarged layer.

At fixed orthonormal laboratory axes \(e_1,e_2\) use the actual repaired density of N-369. Put \(w_i=e_i\times n,\ s_i=|w_i|^2,\ D_L=s_1^{L+1}+s_2^{L+1}\), \(L\ge1\), and \(A=L(2L+3)\). Its direct expression is
\[
 H_L(n,\omega)=\frac{1}{D_L}\sum_{i=1}^2(\omega\cdot w_i)^{2L}
 \big[(1+A)s_i-A(\omega\cdot w_i)^2\big].
\]
At least one \(s_i\ge1/2\). The denominator is positive, the function is analytic on both spheres, and \(H_L\) is unchanged by reflection of \(\omega\) at \(n\). Where \(w_i\ne0\), its component is \(s_i^{L+1}B_L(\omega\cdot a_i)/D_L\), \(a_i=w_i/|w_i|\), \(B_L(y)=y^{2L}[1+A(1-y^2)]\). Its mean relative to uniform solid-angle probability is one. For every \(n\),
\[
 \langle(\omega\cdot n)^2 H_L\rangle
 =\frac{1}{(2L+1)(2L+3)}+\frac{4L}{(2L+1)(2L+5)}\le\frac{2}{L}.
\]

Use the N-369 common momentum law with \(n_e=1.505\,10^{22}\) m\(^{-3}\) and \(n_D=n_T=n_e/2\). The full-number cold population for each species is the smooth, almost filled radial ball of N-350, with summed one-way power \(Q_c<596\) W/m². Choose the strictly sub-cap smoothing with the stated margin. The full-number fast population is a smooth radial bump \(g_{s,M}(|p|)\) on \(M<|p|<2M\), times \(H_L(n(x),p/|p|)\); normalize a fixed bump of \(|p|/M\) at each species number. The interpolation fraction is exactly
\[
 \eta_M=(p_*-p_c)/(p_f(M)-p_c),\qquad p_*=480652.9902\ {\rm Pa}.
\]
Here \(p_c,p_f\) are summed full-number raw scalar pressures, and \(p_f(M)\) is independent of \(L,n\). For large \(M\), \(p_f(M)\) grows proportionally to \(M\), since the velocities on the shell tend uniformly to \(c\). Thus \(0<\eta_M<1,\ \eta_M M=O(1)\), and the launch fast scalar pressure \(\eta_Mp_f\le p_*\). The launch laws are \((1-\eta_M)f_{s,c}+\eta_M g_{s,M}H_L\) throughout the enlarged collar. They have constant scalar pressure \(p_*\), pointwise charge neutrality, zero current, and strict individual 100 eV thermometer margins at all sufficiently large \(M\). The radial masses and the retuning are those of the original material law. The hot-core interpolation below supplies a nonnegative full-vessel extension of this exact material launch. The occupation ceiling follows from the cold margin, disjoint radial supports and the shell peak \(O((1+L)/M^3)\) even before multiplying by \(\eta_M\). [Radial calibration and cold margin](shaped-wall-gyrotropic-isobaric-slab.md) · [Matched reference populations](shaped-wall-grazing-pressure-collar.md)

## Weak evolution and the measured trace

Transport these initial functions along the exact relativistic magnetic characteristics with specular reflection in \(W_D\), with no collision or reaction source. The Lorentz force and reflection preserve \(|p|\). In the static field the smooth flight flow preserves \(d^3x\,d^3p\). At a transverse wall cross-section its induced flux measure is \(|v\cdot n|\,dA\,d^3p\), and reflection preserves that measure. Finite lists of transverse flights therefore give invertible smooth charts. At a fixed energy band, first tangent hits after finitely many regular flights come from a lower-dimensional set. The integral of the number of transverse hits in a finite interval before a singularity is bounded by the finite boundary-time flux measure, by sending each \(k\)-th event to its time and wall phase point. Those event charts have disjoint images for different hit numbers by uniqueness of finite backward histories. Infinite hit accumulation thus has zero bulk phase measure. Flow boxes immediately adjacent to transverse hits give the same conclusion for the boundary flux trace. Integrating ordinary transport on these regular histories gives the collisionless weak transport equation, including reflection cancellation in its boundary terms. These are the N-362 flow and trace estimates applied to each finite compact momentum band; zero momentum is stationary.

A single exceptional boundary phase set suffices for the whole measured gate. In the autonomous field, the property that a backward history becomes singular within lookback \(T\) depends only on the wall phase point. If it had positive boundary flux measure, using that lookback at endpoint times between \(T\) and \(T+1\) would violate the boundary-time null-set result. All earlier lookbacks from regular points are therefore regular. At every endpoint time in \([0,T]\) the estimates below hold for almost every wall point and momentum with the physical crossing measure; in particular they apply to the whole wall and time mean and to the terminal readout. No value assigned on a grazing null set changes the power. At zero time the prescribed material function itself supplies the trace. [Reflected flow, finite histories and weak traces](shaped-wall-characteristic-aperture.md)

## Uniform control of pressure, density and power

First fix one finite \(L\). On the compact pair of spheres both first derivatives of \(H_L\) are bounded by a finite constant \(C_L\); this includes normals parallel to either laboratory axis. One can take \(C_L=160L^2\) for each sphere derivative. Indeed \(\|B_L\|_\infty\le 2(L+1)\) by \(z^L(1-z)\le1/(L+1)\). In differentiating \(B_L\) use \(|y|^{2L-1}(1-y^2)\le1/L\); summing the three resulting terms gives \(\|B'_L\|_\infty\le2L+4A\le22L^2\). Write the normalized weights as \(\beta_i=s_i^{L+1}/D_L\). On directions where the axes are defined, \(\sum_i\beta_i/\sqrt{s_i}\le2\sqrt2\) since the largest \(s_i\) is at least \(1/2\). For a unit change of \(n\), \(|ds_i|\le2\sqrt{s_i}\), \(|da_i|\le1/\sqrt{s_i}\) and \(\sum_i|d\beta_i|\le4(L+1)\sum_i\beta_i/\sqrt{s_i}\). The weight and director contributions to the normal derivative sum to at most \(16\sqrt2(L+1)^2+44\sqrt2 L^2<160L^2\). Continuity of the direct polynomial quotient extends the bound across the zero axes. The momentum-angle derivative costs only \(22L^2\).

On a fast flight \(|\dot\omega|\le |q_s|c B_*/M\) and \(|\dot n|\le c C_n/D\). At every specular return \(H_L\) has exactly the same value on the two sides. Summing its change on the flights bounds the absolute change of its angular factor by
\[
 \delta_L=T C_L\big(c C_n/D+\max_s |q_s|cB_*/M\big).
\]
The number of reflections does not enter. For any target precision \(\delta>0\), take finite \(M,D\) large enough that \(\delta_L<\delta\), the tubular clearance holds, and the radial calibration margins apply. For example it suffices to take \(D>320L^2Tc C_n/\delta\) and \(M>320L^2T\max_s|q_s|cB_*/\delta\), also enforcing the preceding geometric and calibration thresholds. The cold radial ball is invariant exactly. The difference from the frozen launch reference throughout the protected collar, including its flux trace, is bounded in absolute value by \(\eta_M g_{s,M}(|p|)\delta\). Integrating this inequality yields
\[
 |n_s(t)-n_s(0)|\le\eta_M n_s(0)\delta,\qquad
 |p_s(t)-p_s(0)|\le \eta_M p_{s,f}(M)\delta,\qquad
 |p(t)-p_*|\le p_*\delta .
\]
Here the pointwise comparisons use the reference evaluated at the same spatial point, and \(p\) denotes one third of the actual kinetic stress trace. For sufficiently large \(M\) the initial pressure-per-particle readings have a uniform strict margin below 100 eV, since the per-particle fast pressure differences between masses tend to zero and the cold ball pressures are small. Taking \(\delta\) sufficiently small therefore keeps the three temperature readings below the cap throughout the gate.

On the fast shell write \(K\) for kinetic energy and \(V\) for speed. The radial total weight \(\sum_s\eta_M\int K V g_{s,M}\,d^3p\) is at most \(3c p_*\), using \(K\le p\cdot v\). At launch the mean incoming cosine weighted by \(H_L\) is at most \(\sqrt{2/L}\) by Cauchy–Schwarz. A uniform angular error \(\delta\) adds at most \(\delta/4\), since the uniform incoming cosine on the sphere has mean \(1/4\). Thus the **total gross** incident power obeys
\[
 Q(t,x)\le Q_c+3c p_*\big(\sqrt{2/L}+\delta/4\big).
\]
For instance \(L=10^{30}\) and \(\delta\le10^{-15}\) give \(Q<597\) W/m² for every time in the physical trace sense above. These conservative choices illustrate finite parameters. The example uses a large laboratory scale and highly relativistic rare carriers. Neither optimization of the scale nor engineering feasibility is implicit in the bound. Choosing a still smaller \(\delta\) achieves any prescribed positive scalar-pressure tolerance on the same finite time interval. More generally the uniform transport estimate applies to any fixed smooth normal-dependent specular angular profile, with its true initial angular incidence substituted for \(\sqrt{2/L}\).

The common, reversal-even launch reference has zero electric charge and current at every collar point. Consequently, with \(q_s\) the actual species charges,
\[
 |\rho_q(t)|\le\eta_M\delta\sum_s|q_s|n_s(0),\qquad
 |j(t)|\le c\eta_M\delta\sum_s|q_s|n_s(0).
\]
These control the physical sources omitted by the frozen vacuum Maxwell field. For any smooth vector test function \(\xi\) compactly supported in the protected gas collar, at almost every time,
\[
 |\langle\nabla p-j\times H_D,\xi\rangle|
 \le \|p-p_*\|_\infty\|\operatorname{div}\xi\|_1+
     \|j\|_\infty\|H_D\|_\infty\|\xi\|_1.
\]
This follows by integrating the scalar-pressure term by parts; the integral of \(p_*\operatorname{div}\xi\) vanishes. These residuals can be made arbitrarily small in the indicated norms. The construction does not solve the nonlinear self-consistent Maxwell equations, establish an exact scalar force law, or provide core burn or gain.

There is an obstruction to taking an exact operating equilibrium as a limit of these small residuals. The unscaled cold pressure is less than 1 Pa. The retuned shell initially carries \(p_*-(1-\eta_M)p_c>480000\) Pa, and still carries more than 480000 Pa in the protected collar when \(\delta\le10^{-6}\). Yet its number fraction tends to zero and all its momenta have magnitude at least \(M\), preserved by the dynamics. Every fixed bounded momentum set eventually misses that pressure-bearing population. The energy-weighted measures are not uniformly tight, even at launch. Weak convergence on bounded momentum sets may retain only the cold population. It gives no limiting ordinary distribution with the prescribed pressure; the increasing vessel size poses a separate limit issue.

## The same vessel can have a hot core and nearly uniform pressure throughout

For the full construction, take spatially homogeneous radial Maxwell–Jüttner momentum laws \(f_{s,h}\) at exactly 15 keV with \(n_{e,h}=10^{20}\) and \(n_{D,h}=n_{T,h}=n_0=5\,10^{19}\) m\(^{-3}\). Their total raw pressure is exactly \((10^{20}+2n_0)\,(15\,{\rm keV})=p_*\) in SI units. Their kinetic energy density is at least \(3p_*/2=(90\,{\rm keV})n_0\), because \(p\cdot v\le 2K\). The electron peak relative to the spin ceiling is at most \(n_{e,h}h_{\rm P}^3/[2(2\pi m_e\,15\,{\rm keV})^{3/2}]<10^{-14}\), using the nonrelativistic Gaussian lower bound for the relativistic partition function. [Protected core data and cut geometry](shaped-wall-protected-pulse-performance.md) · [Radial partition and spin estimate](shaped-wall-opposite-bulk-drifts.md)

Choose a smooth cutoff \(0\le\chi_D(x)=\chi(x/D)\le1\). It is one on an exterior reference collar, vanishes before the signed-distance chart ends, and its support stays a fixed positive reference distance from the minor-radius core \(r\le0.66\ell\). Such disjoint neighborhoods exist on the sufficiently weak shaped members. Enlarge \(D\) so the exterior plateau contains the wall's full backward \(cT\) layer and the core region has more than \(cT\) clearance from the cutoff support. Throughout the vessel prescribe
\[
 f_{s,0}=(1-\chi_D)f_{s,h}+\chi_D(1-\eta_M)f_{s,c}
        +\eta_M g_{s,M}(\chi_D H_L).
\]
Extend the product \(\chi_DH_L\) by zero away from the normal chart. The cutoff is smooth with support inside that chart. This convex initial mixture preserves occupation, neutrality, zero current and the exact scalar pressure \(p_*\) pointwise. On the physical wall it is exactly the repaired N-369 datum.

Along any regular history \(|\Delta\chi_D|\le\delta_\chi=cT\|\nabla\chi\|_\infty/D\). For fast momenta, using the product rule and exact reflection invariance,
\[
 |\Delta(\chi_D H_L)|\le\delta_A
 =cT\left(\frac{\|\nabla\chi\|_\infty\|H_L\|_\infty+C_n C_L}{D}
                  +\frac{\max_s|q_s| B_* C_L}{M}\right).
\]
Both fields here are globally defined. The retuned fast component uses this angular bound only on its own momentum shell. The hot and cold components are radial at every momentum and require only the cutoff bound. Consequently throughout the vessel and the finite gate,
\[
 |f_s(t,x,p)-f_{s,0}(x,p)|
 \le\delta_\chi[\,f_{s,h}+(1-\eta_M)f_{s,c}\,]+\eta_M g_{s,M}\delta_A .
\]
The unbounded radial hot law is integrable with every measured energy and momentum weight; the reflected flow construction applies by exhaustion with finite bands. Integration bounds the scalar pressure error by \(\delta_\chi(p_*+p_c)+\delta_Ap_*\). It bounds the charge-density error by \(\sum_s|q_s|[\delta_\chi(n_{s,h}+n_{s,c})+\eta_M n_{s,c}\delta_A]\), and the current magnitude by \(c\) times that quantity. Thus the preceding weak scalar-force estimate holds for every test compactly supported in the **full gas interior**. With \(L\) fixed the two errors can be made arbitrarily small by finite independent choices of \(M,D\). This is a common set of distributions and fields for the wall, core, charge, current and pressure estimates.

On the protected hot region every backward history sees only \(f_{s,h}(|p|)\); the hot laws are preserved there exactly. All cuts with label \(r\le0.60\) in N-285 lie in that region. Their net particle and thermal kinetic-energy fluxes are zero by reversal symmetry at each phase-space radius. With the hot plateau through physical minor radius \(0.66\ell\), the same geometry gives the N-285 baseline \(V_*(r)=V_1\min(0.64,0.99r)^2\) of hot volume inside every cut. This supplies the corresponding particle inventories and thermal-energy floor; the bulk correction vanishes in the homogeneous hot population and the rest energy above constituent masses is nonnegative elsewhere by the mass-shell triangle inequality. This pulse has no fusion source and produces no nuclear release. Its absorbed nuclear gain is zero, below the target of 1.69, even though the same construction meets the hot core and cold material readouts.

## The originally linked degree and momentum scales

The heat bound also holds if a positive \(M_0\) is prescribed **before** taking \(k\) large and \(M=M_0k^2,\ L=k^5\). A different argument handles the rapidly narrowing angular lobes. Fix the gate, take \(D=D(k)\) large enough that \(cT\|\nabla n\|\le k^{-4}\) and \(\sup |H_D\cdot n|/B_*\le k^{-4}\) over the relevant enlarged layer. The cumulative magnetic angle on a fast flight history is bounded by \(\beta k^{-2}\), where \(\beta=\max_s|q_s|c B_* T/M_0\) is independent of \(k\). Put \(\delta_0=k^{-12/5}\). Evaluate each lobe separately at the initial phase point of a regular backward history.

* If \(|e_i\times n|<1/3\) at the observation point, then it is at most \(1/2\) at launch for sufficiently large \(k\) by the travelled-length bound. The lobe's weight at launch is at most \(2^{-(L+1)}\), since the other or larger squared axis length is at least \(1/2\).
* Otherwise \(|e_i\times n|\ge1/4\) on the whole path. The tangent vectors \(a_i=(e_i\times n)/|e_i\times n|\) and \(t_i=n\times a_i\) consequently have spatial derivatives bounded by fixed multiples of \(\|\nabla n\|\). When the initial transverse sine \(\sqrt{1-(\omega\cdot a_i)^2}\) exceeds \(\delta_0\), its full angular density is at most \((1+A)\exp(-L\delta_0^2)=(1+A)\exp(-k^{1/5})\). This estimate holds irrespective of where that ray subsequently goes.
* For the remaining cone set \(u=\omega\cdot n,\ z=\omega\cdot t_i\), with both initial absolute values bounded by \(\delta_0\). Reflection preserves \(|u|\) and \(z\) exactly. Summing each flight's derivative gives \(|u|\le\delta_0+\beta k^{-2}+O(k^{-4})\le C_U k^{-2}\) along the entire path. The \(t_i\)-component of \(\omega\times H_D\) has absolute value at most \(B_*|u|+|H_D\cdot n|\): in the oriented \((a_i,t_i,n)\) frame it is \(u(H_D\cdot a_i)-(\omega\cdot a_i)(H_D\cdot n)\). Thus \(|z|\le\delta_0+O(k^{-4})+\beta k^{-2}(C_U k^{-2}+k^{-4})\le C_Z k^{-12/5}\). This uses the change of \(t_i\) along smooth flights, and introduces no factor counting impacts.

At the observation point the last set lies in two spherical rectangles measured by the same local \((n,t_i)\) coordinates, independently of the number and times of earlier hits. Writing \(U=C_Uk^{-2},\ Z=C_Zk^{-12/5}\), the area element on either branch is \(du\,dz/\sqrt{1-u^2-z^2}\). For sufficiently large \(k\) its multiplier is at most two. The total area is therefore at most \(16UZ\) and its incoming-cosine integral is at most \(16U^2Z\), before uniform-sphere normalization. The peak of each repaired lobe is \(O(L)\): for \(0\le y^2=x\le1\), \(x^L(1-x)\le1/(L+1)\). Its maximum contribution to the measured angular integral is thus \(O(k^5 k^{-4}k^{-12/5})=O(k^{-7/5})\). The inactive lobes and the off-cone polynomial tails are smaller. The retuned radial weight is bounded independently of \(k\) by \(3cp_*\), so the entire fast incidence is \(O(k^{-7/5})\), uniformly over regular endpoints through \(T\). With \(Q_c<596\), this second family also has total charged incidence below 597 W/m² for sufficiently large finite \(k\) at every fixed \(M_0>0\). Its directional estimate addresses heat; the preceding fixed-\(L\) construction supplies the independent arbitrarily accurate bounds on the full collar moments.

## Verification

The Lean module checks reflection of both direction coordinates, the sum over any finite number of flights, pressure retuning, independent scale selection, integration of the uniform angular discrepancy, the repaired variance and explicit power trial, thermometer margins, the two directional widths, the sphere-coordinate Jacobian bound and the linked heat exponent. The module also checks the core calibration and interpolation error. It builds without warnings, and the individual axiom audit covers all 18 theorems with only standard Lean/Mathlib axioms. The smooth flight, reflected weak trace and normal tube arguments are supplied here and in N-362. [Lean module](../../PlasmaLean/Design/WeakAngularWallPulse.lean)
