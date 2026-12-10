# Which finite-Larmor-radius layers can carry the pressure through a burn?

| Field | Value |
|---|---|
| ID | N-296 |
| Kind | Positive stationary kinetic slab, a fourth-moment obstruction, and a two-time stress test on the shaped torus |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-222, N-225, N-258, N-265, N-275, N-279, N-280, N-293 |
| Dependency requirement | The planar obstruction uses stationary collisionless full-particle transport, zero electric field, tangent magnetic field and finite indicated moments. The toroidal gate test uses an actual pressure rise and unchanged electromagnetic endpoint tractions on two enclosing surfaces. |
| Produces | A neutral positive scalar-pressure layer matching the sheared end fields with a pressure pedestal, and a quantitative exclusion independent of how the current within a thin layer is generated |
| Status | Manuscript kinetic and geometric reductions. Lean checks momentum-orbit integration by parts, the endpoint argument, positive mixture parameters, relativistic endpoint separation, pressure/time scaling, integrated stress limits and SI thresholds. |
| Last updated | 11 December 2026 |

A positive stationary planar plasma can replace a sharp N-222 magnetic shear with a smooth conduction current, **exactly scalar particle stress and zero total mass flow**. The explicit construction below requires a populated exterior whose pressure exceeds roughly twice the original pressure jump. A fourth normal momentum moment forces genuinely nongyrotropic stress in any stationary collisionless planar transition to vacuum with zero electric field. A separate result concerns the burn itself. For the pressure-normalized four-percent D–T gate, an annulus with outer-to-inner radius ratio at most **1.0081**, enclosing the transition and its causal buffers, cannot be in static scalar balance at both endpoints with magnetic strength at most **5.2 T** in both snapshots. Concentrating magnetic or anisotropic particle stress has a measurable cost. [N-222 actual shaped configuration](../reasoning/2026-12-10-shaped-wall-equilibrium/README.md) · [Earlier positive kinetic shear](../reasoning/2026-12-10-shaped-wall-equilibrium/kinetic-shear-layer.md) · [Lean module](../../PlasmaLean/Design/GyrotropicPressureSupport.lean)

## A fourth moment tests gyrotropy in any stationary planar layer

First take an arbitrary collisionless stationary full-particle distribution in one spatial coordinate \(x\). Let \(p_t=(p_y,p_z)\), let \(E=0\) denote the electric field, and write the tangent magnetic field as \(B=(0,-A'_z,A'_y)\). In this paragraph \(C_s=c^2/E_s\), with \(E_s\) the total particle energy, or \(C_s=1/m_s\) in classical mechanics. Define \(U=\sum_s(3q_s^2)^{-1}\int C_s p_x^4 f_s\,d^3p\) and \(G_i=\sum_s q_s^{-1}\int C_s p_i p_x^2 f_s\,d^3p\) for tangential \(i\). Multiplication of stationary Vlasov by any momentum test \(\varphi\), followed by integration by parts, gives
\[
 \partial_x\int v_x\varphi f_s\,d^3p
     =q_s\int f_s(\mathbf v\times B)\cdot\nabla_p\varphi\,d^3p .
\]
Choose \(\varphi=p_x^3/(3q_s^2)\), then \(\varphi=p_i p_x/q_s\). The normal component of the magnetic cross product is \(C_s p_t\cdot A'\); its tangential components are \(-C_s p_x A'\). Therefore the *actual spatial moments* obey
\[
                U'=G\cdot A',\qquad G'=(\Pi_{tt}-\Pi_{xx}I)A'.       \tag{1a}
\]
A separately populated trapped orbital branch satisfies the same identities whenever its weak moments and their fluxes exist. No global canonical representation, reflection symmetry, small-orbit expansion or analyticity of the distribution is used. For weak solutions one may truncate the polynomials first and pass to the limit under the corresponding moment and tail bounds. In a time-dependent problem the temporal derivatives of the two test moments occur on the left; collisions, reactions and electric fields contribute their own right-hand moments. Dropping these terms in a burn would turn a stationary obstruction into an invalid dynamical assertion.

In a stationary planar layer with normal \(x\), electric field zero and vector potential \(A(x)=(A_y,A_z)\), take full particle distributions
\[
 f_s=F_s(E_s,p_t+q_sA),\qquad v_i=C_s p_i,\qquad
 C_s=c^2/E_s,\quad E_s=(m_s^2c^4+c^2|\mathbf p|^2)^{1/2}.
\]
The nonrelativistic version uses \(E_s=|\mathbf p|^2/(2m_s)\) and \(C_s=1/m_s\). Any such regular distribution solves the steady particle Vlasov equation for the specified fields by the exact constants of motion. To solve Maxwell as well it must be charge neutral for \(E=0\) and generate the required current. Use laboratory raw particle stress \(\Pi_{ij}=\sum_s\int C_s p_i p_j f_s\,d^3p\). No angular symmetry of \(F_s\) in tangential momentum is needed. Assume finite moments and sufficient domination to differentiate twice in \(A\) and integrate by parts. [Channell's canonical equilibrium construction](https://doi.org/10.1063/1.861357) · [Asymmetric kinetic current sheets](https://doi.org/10.1002/2017GL074168)

Define the positive scalar function on **potential space**
\[
 U(A)=\sum_s\frac1{3q_s^2}\int C_s p_x^4 F_s(E_s,p_t+q_s A)\,d^3p.
\]
For each tangential index \(j\), the momentum rotation \(L_j=p_x\partial_{p_j}-p_j\partial_{p_x}\) preserves \(E_s,C_s\) and the volume \(d^3p\). On the full density \(L_j f_s=p_x\partial_{P_j}F_s\), \(P=p_t+q_s A\). Hence differentiating an integral containing \(p_x^k\) once replaces \(p_x^k\partial_{P_j}F_s\) by \(p_x^{k-1}L_j f_s\). Integrating by parts gives, for tangential \(i,j\),
\[
 \partial_{A_i}\Pi_{xx}=\sum_s q_s\int v_i f_s\,d^3p=j_i,\qquad
 \partial_{A_i}U=\sum_s q_s^{-1}\int C_s p_i p_x^2 f_s\,d^3p,\qquad
 \partial_{A_jA_i}U=\Pi_{ij}-\delta_{ij}\Pi_{xx}.                  \tag{1}
\]
The two rotation derivatives needed for the last two formulas are \(L_i p_x^3=-3p_i p_x^2\) and \(L_j(p_i p_x)=\delta_{ij}p_x^2-p_ip_j\). This argument also follows by periodic integration on each rotation circle. It uses full particle moments at their physical position and has no small-orbit expansion. The mixed normal/tangential stresses vanish by reflection in \(p_x\).

Suppose the physical raw particle stress is **gyrotropic** about the tangent field, with arbitrary \(p_\parallel-p_\perp\). Since \(b_x=0\) for \(b=B/|B|\), \(\Pi_{tt}-\Pi_{xx}I=(p_\parallel-p_\perp)b_t b_t^{\mathsf T}\). But \(B_t=(-A'_z,A'_y)\) is perpendicular to \(A'\). Hence (1a) gives \(G(x)=g\) constant and \(U(x)=g\cdot A(x)+C\). A zero of \(B\) also has \(A'=0\). If \(A'(x)\to V_\pm\) as \(x\to\pm\infty\) then \(A(x)/x\to V_\pm\). Finite limiting \(U\) at each end implies \(g\cdot V_\pm=0\). On the N-222 sheared slab the two magnetic end vectors, hence their quarter-turns \(V_-,V_+\), are independent. Thus **\(U\) has the same value at both ends**. A positive hot isotropic population has \(U>0\); a vacuum with vanishing fourth moment has \(U=0\). If \(G=0\) at one endpoint, as for an isotropic plateau or exact vacuum, the same obstruction holds even for parallel end fields. An exterior density tending to zero alone permits an increasingly energetic tail; this is why vanishing of the indicated moment matters in an asymptotic vacuum.

The same argument quantifies genuinely nongyrotropic stress over **finite physical width** \(d\). Parametrize the potential curve by arclength \(s\) from the exterior, with total \(S=\int|B|\,dx\). Let \(\xi\) bound \(|(\Pi_{tt}-\Pi_{xx}I)\,\partial_sA|\) over the layer and put \(G_e=|G(x_e)|\), the measured odd moment at the exterior. Integrating (1a) gives \(|G(s)|\le G_e+\xi s\). A second integration gives
\[
             |U_h-U_e|\le G_eS+\tfrac12\xi S^2,\qquad S\le B_{\max}d .
\]
Every exactly gyrotropic tensor has zero contribution to \(\xi\), including one with highly unequal parallel and perpendicular pressures. An isotropic endpoint has \(G_e=0\). At the 320 kPa pressure-normalized 15 keV hot endpoint below the D and T rest terms alone give \(U_h>62.4\ {\rm Pa\,T^2m^2}\), since each density exceeds \(0.6657(5\times10^{19})\ {\rm m}^{-3}\). If the **measured** contrast is at least \(62\ {\rm Pa\,T^2m^2}\), \(G_e=0\) and \(B_{\max}\le5.2\) T, a 1 mm layer requires \(\xi>4.58\) MPa; a 2 cm layer requires \(\xi>11.4\) kPa. These endpoint-moment tests also apply to compact spectra or finite samples of an approximate vacuum with controlled \(G_e,U_e\); they do not require a Maxwellian with its unbounded tail to terminate exactly at a finite position.

For a homogeneous Maxwell–Jüttner endpoint of temperature \(\Theta\) in energy units, integration by parts in \(p_x\) gives \(\langle C_s p_x^4\rangle=3\Theta\langle p_x^2\rangle\) and \(c^2\langle p_x^2\rangle=\Theta(\langle E_s\rangle+\Theta)\). Thus \(U=\sum_s n_s\Theta_s^2(\langle E_s\rangle+\Theta_s)/(q_s^2c^2)\). Assembling the N-279 hot and cold preparations at the ends of the sheared slab would give **\(U_{\rm hot}>180 U_{\rm cold}\)**. Indeed the hot side has \(n_0\) each of D and T at 15 keV, the cold side \(300n_0\) each of D and electrons at 0.1 keV. After dividing out the common units and \(n_0\), discard all positive hot terms except the two nuclear rest energies. On the cold side each mean kinetic energy is below 1 keV. The comparison reduces to \(15^2(1.875\times10^6+2.8\times10^6)>180(300)(0.1)^2(1.877\times10^6+512+2.2)\). This concerns the proposed sheared planar layer with those endpoint spectra. Tangential spatial derivatives in a genuinely three-dimensional kinetic layer can change its moment balance. [Hot and cold spectra and Jüttner bounds](shaped-wall-isobaric-causal-burn.md)

The earlier exact positive slabs support normal force through \(\partial_x\Pi_{xx}\). In one dimension the tangential/tangential part of the stress need not contribute to its divergence even when it differs from \(\Pi_{xx}I\). Equation (1a) explains why some departure even from gyrotropy is necessary in their hot-to-vacuum sheared layers. Electrostatic layers and genuinely three-dimensional fields introduce other terms in the weak moments. [Previous finite-width interface and known limitations](../reasoning/2026-12-10-shaped-wall-equilibrium/kinetic-interface.md)

## A positive stationary scalar layer with the same magnetic shear

Use the earlier **nonrelativistic** planar construction with bounded pressure potential \(P_*(A)\), hot endpoint \(P_h>0\) and vacuum endpoint zero. Its equation is \(-A''=\mu_0\nabla_A P_*\). The explicit potential is a positive sum of two Gaussian CDF fronts, so both \(P_*\) and its known species-dependent preimages under tangential Maxwellian convolution lie in \([0,P_{\max}]\). Select the potential length large enough that all inverse CDF widths are real for the temperatures below. Constants shifted onto the pressure make no change to this same ODE or its two magnetic end vectors. [Two-front potential, preimages and shear orbit](../reasoning/2026-12-10-shaped-wall-equilibrium/kinetic-shear-layer.md)

Use two neutral pairs, D/e at temperature \(\Theta\) and T/e at \(\Theta'\), where
\[
 \frac{\Theta'}{\Theta}
 =\frac{(m_D+m_e)(m_T-m_e)}{(m_D-m_e)(m_T+m_e)},\qquad
 k=\frac{(m_D-m_e)\Theta}{(m_T-m_e)\Theta'},\qquad
 L=2(\Theta-k\Theta')>0 .
\]
Each member of the first pair has spatial density \(P_*(A)/L\). Each member of the second has density \(k(P_{\max}-P_*(A))/L\). For each individual Maxwellian use its own CDF preimage or its positive complement, evaluated at \(A+p_t/q_s\). These are positive ordinary full-orbit distributions. Pairwise equality of the convolved densities gives exact local neutrality. The total normal pressure is \(P_*(A)+2k\Theta'P_{\max}/L\), so (1) gives precisely the physical conduction current required by Ampère.

Since \(p_x\) occurs only in the independent Maxwellian normal factor, \(U=\sum_s (m_s\Theta_s^2/q_s^2)n_s(A)\). The coefficient of \(P_*\) in this expression vanishes by \((m_D+m_e)\Theta^2=k(m_T+m_e){\Theta'}^2\). The whole pressure tensor is isotropic by (1). The actual total tangential mass flux also vanishes: for each Maxwellian \(\int p_t f_s\,d^3p=(m_s\Theta_s/q_s)\nabla_A n_s\), and \((m_D-m_e)\Theta=k(m_T-m_e)\Theta'\). Reflection cancels its normal component. The raw tensor therefore equals the pressure tensor in the barycentric rest frame. The two electron tags are simply additive positive parts of a single electron distribution.

The exterior pressure pedestal divided by the supported jump is
\[
 \frac{p_{\rm ext}}{P_h}=\frac{m_D-m_e}{m_T-m_D}\frac{P_{\max}}{P_h}.
\]
The mass factor is about 2.01; \(P_{\max}/P_h\ge1\). At \(\Theta=10\) keV the hotter tag has almost the same temperature. A 320 kPa jump then requires more than 0.63 MPa asymptotic T/e pressure. Even the electrons alone in that outer Maxwellian have gross incident power \(p_{\rm ext}\sqrt{\Theta'/(2\pi m_e)}>10^{13}\) W/m² in this classical model. A planar specular cut is kinematically admissible because all four distributions are even in the normal momentum; it returns this incident energy in the outgoing particles. An absorbing cold sink would change the state. Thus the construction demonstrates actual smooth current and scalar pressure at launch for a populated edge, with a quantified wall cost. Its tangential canonical momenta rely on two translational symmetries absent from the prescribed torus. Its stationary equations omit reactions and collisions. [Actual shaped-wall current and finite-width limitations](sharp-sheets-finite-pulse.md)

## Testing the reactive layer on the torus itself

Let \(r\) be distance from the central circle of major radius \(R=N\ell\), \(s=R\phi\), \(h=1+(r/R)\cos\theta\). On the shell \(a<r<b\) take \(X=e_r/(rh)\). The field is smooth on this shell and **exactly divergence free** since the volume density is \(hr\,dr\,d\theta\,ds\). At either round \(r\) surface \(X\cdot e_r\,dS=d\theta\,ds\). The two boundary pressure terms thus have identical angular weights. Bars below use the uniform probability measure in \((\theta,s)\). The two tori need not be magnetic surfaces.

Compare an initial and a later snapshot of one regularization. On both boundary tori suppose the full magnetic traction is unchanged and the particle stresses remain isotropic, as occurs in the protected plateaus below. Let \(D=\Delta(\bar p_{\rm inner}-\bar p_{\rm outer})\) in pascals. If both snapshots solve static scalar ideal balance, testing the **difference** of their stress tensors with \(X\) gives
\[
 \mu_0D=\int_a^b\overline{\Delta {\cal K}(B)}\,\frac{dr}{r},\quad
 {\cal K}(B)=B_\theta^2-B_r^2+
 \frac{r}{Rh}\{\cos\theta(B_s^2-B_r^2)+\sin\theta B_rB_\theta\}.       \tag{2}
\]
Indeed \(hr\,B\cdot\nabla_BX={\cal K}(B)/r\) in the orthonormal tube frame, including the derivative of the azimuthal basis. The shell scalar pressure and isotropic magnetic pressure vanish from the interior pairing. The outward wall term in the stress difference is \(-D\) times the common angular area. The sign in (2) makes added poloidal hoop tension capable of supporting an increased inward pressure difference. For a straight planar layer the two unchanged endpoint fields force \(D=0\) in any pair of static snapshots. The curved shell retains a finite hoop-stress allowance. No tangential symmetry or current gradient bound was used in (2).

For a gyrotropic *physical raw stress* \(p_\perp I+(p_\parallel-p_\perp)\widehat B\otimes\widehat B\), replace \({\cal K}(B)\) in (2) by
\[
 [\,|B|^2+\mu_0(p_\perp-p_\parallel)\,]\,{\cal K}(\widehat B).
\]
A finite drift, a nongyrotropic stress, electrostatic stress or a material membrane must be included separately if present. For a unit direction with squared transverse pitch \(B_r^2/|B|^2+B_\theta^2/|B|^2\le \eta\), one has \(|{\cal K}(\widehat B)|\le\eta+2\kappa\), \(\kappa=\sup r/(Rh)\). The N-265 high-repeat geometry gives \(\kappa<10^{-12}\) for shells inside that vessel. Using \(\eta=1\) needs no direction measurement. Over a shell of fractional thickness \(\delta=(b-a)/a\) its radial weight is \(\log(b/a)\le\delta\). Thus for two fields bounded by \(B_{\max}\) and two pressure anisotropies bounded in modulus by \(A\),
\[
 |D|\le 2(B_{\max}^2/\mu_0+A)(\eta+2\kappa)\log(b/a).                 \tag{3}
\]
This controls fluctuations as well as the mean field. In the scalar case, even without a field cap, (2) gives \(\int_a^b\overline{|B(t)|^2+|B(0)|^2}\,dr/r\ge\mu_0|D|/(1+2\kappa)\). As \(\delta\downarrow0\), uniform integrability of the squared fields in these rescaled coordinates is incompatible with a fixed positive \(D\). In particular a strong \(L^2\) approximation in the same normalized chart cannot hide this missing stress in the shrinking shell. At \(D\ge372000\) Pa the required sum is above **0.4649 T²**. This is energy integrated against \(dr/r\) and the angular probability measure, rather than a pointwise field threshold.

## What the specified fusion source does to the two endpoints

On the hot side prepare a spatially homogeneous radial electron/D/T mixture with no initial alpha population. Take the 15 keV common-temperature, energy- and momentum-matched BGK and the selected energy-dependent D–T loss and two-body alpha gain with conditionally isotropic emission of N-258. Spatially homogeneous radial distributions solve that model in **any static curl-free magnetic plateau field** with \(E=0\). Magnetic rotation kills every radial distribution, the net current is zero, and Maxwell admits the fixed harmonic field. A cold, homogeneous, nonreacting neutral single-ion/electron plateau at common temperature likewise remains stationary. Exact vacuum with zero currents also solves its plateau equations.

In a finite-speed solution the two comparisons persist at boundary surfaces whose backward cones lie wholly in their respective plateaus through the gate. For an exterior vacuum this statement requires a well-defined vacuum extension of the collision/source law and causal uniqueness, or a direct vacuum domain-of-dependence argument for the actual solution. The argument is conditional on a regular causal evolution where needed. Equivalently use the directly measured endpoint tractions and isotropic pressure change in (2). A newly smoothed field need not have identical values on the *two* surfaces; what matters is equality of the field at *each* surface between the two times. The actual toroidal radius ratio in (3) includes the initial transition, any corrugation of the sheet, and the buffers. The original vacuum-to-conductor spacing alone does not imply this full width. For a clean causal test the two buffers must together accommodate \(2cT\); a literal 1 mm laboratory gap cannot protect two plateaus over seconds. At fixed dimensionless shell thickness the pulse constructions permit very large physical dilations, subject to their own physical realization conditions. [Finite-speed local comparison](shaped-wall-causal-burn.md) · [Nonperturbative size qualification](shaped-wall-isolated-guide-stress.md)

The 5 T N-222 operating example has a pressure jump of about 320.4 kPa. Match it by setting the initial hot pressure \(p_*\ge320000\) Pa and multiplying the N-258 homogeneous densities and its common BGK frequency by \(\lambda=p_*/480652.9902\). More precisely the full homogeneous solution becomes \(f^\lambda(t,p)=\lambda f(\lambda t,p)\): the common target is linear under density scaling at fixed temperature and bulk velocity, and the binary source is quadratic. Its four-percent gate occurs before \(6.2/\lambda<9.32\) s. Its pressure increase is at least \(\lambda(1040000-480652.9902)>372000\) Pa, and the stationary exterior contributes no increase. For an initial nonzero exterior pressure, match the *difference* using the actual hot pressure; the same lower bound holds whenever \(p_*\ge320000\) Pa and the stated hot/outer evolutions apply. This is an exact rescaling of the declared surrogate model. It changes the frequency together with density, keeps temperatures fixed and makes no identification with a Coulomb collision law. [Closed reacting mixture and four-percent clock](shaped-wall-coupled-collisional-burn.md) · [Source pressure and endpoint normalization](shaped-wall-ignition-force-balance.md)

For \(\mu_0\ge1.25\times10^{-6}\) H/m, \(B_{\max}=5.2\) T, \(\kappa\le10^{-12}\) and \(\delta\le0.0081\), (3) with scalar pressure permits **less than 350.5 kPa**, below the required 372 kPa. At \(\delta\le0.001\) it permits less than 43.3 kPa; the preceding energy bound already forces a peak above 15.2 T in at least one snapshot. If the field direction also stays within squared transverse pitch \(0.15\), a gyrotropic replacement at \(\delta\le0.0081\) needs \(|p_\parallel-p_\perp|>131\) MPa somewhere in one of the two snapshots. For positive species momentum fluxes this requires scalar third-trace pressure above 43.6 MPa there. The pitch limit is an additional condition on the **entire layer and both snapshots**. No ideal stability of the smoothed layer follows from the sharp N-222 energy principle.

Gyrotropy of the pressure tensor allows a perpendicular conduction current, as the positive planar construction illustrates. A fully gyrophase-independent *particle distribution at position* instead has zero perpendicular first moment. In guiding-center variables a nonuniform distribution is pushed forward over displaced gyro-orbits before computing physical current; its inferred drift, magnetization and polarization currents must reconstruct the same charge/current entering Maxwell. Adding an independent magnetization current to the already integrated full-particle current would double count this response. Equations (2)–(3) apply directly to that full state. A wider layer, changing endpoint tractions, strong agyrotropic stress or a changing momentum density can modify the budget; instantaneous dynamic momentum conservation is compatible with the burn. No all-geometry equilibrium exclusion or construction of a stable toroidal collisional layer follows. [Brizard and Hahm, particle pushforward and gyrokinetic Maxwell equations](https://doi.org/10.1103/RevModPhys.79.421) · [Finite-time momentum balance on the shaped device](shaped-wall-mean-burn-stress.md)

The Lean module checks the microscopic full-Vlasov tests and periodic rotation integral, the gyrotropic null direction and constant-gradient/asymptotic argument, the finite-width agyrotropy test, the complementary positive parameters and the endpoint numerical mismatch. For the reactive gate it checks the pressure/time rescaling consequences, the field-direction multiplier bound, the radial logarithmic measure, the integrated two-snapshot budget and the numerical exclusion and anisotropy costs. The phase-space disintegration, Gaussian inverse populations, Euclidean covariant derivative calculation and conditional kinetic comparison are manuscript steps. [Formal declarations](../../PlasmaLean/Design/GyrotropicPressureSupport.lean)
