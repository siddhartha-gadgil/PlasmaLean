# Full thermal orbits on the prescribed bent wall

For each sufficiently small member of the fixed N-220 wall family, the filled harmonic guide confines a specified majority of full, collisionless thermal particle trajectories through a fixed operating time. With a 2 m reference minor radius, 5 T comparison field and 10 keV launch temperature, the estimates below retain more than **95.37% of initial kinetic energy and 95.73% of particles of each of D, T and electrons for 16 s**, provided the measured relative guide-field error on the tested tube is at most $10^{-13}$. The straight-limit field convergence ensures existence of suitable members. The required amplitude has no evaluated threshold. The same orbit test applies within the central region of the nominal pressure-bearing branch using its own field. The result concerns a launch population in prescribed fields. Its validity requires collisionless evolution and does not establish heat balance or a kinetic equilibrium.

## Exact full-particle identity

Use laboratory cylindrical coordinates $R,\phi,z$, with $R>0$, and write the comparison toroidal field as $B_g e_\phi=(C/R)e_\phi$, $C=B_*R_0>0$. All quantities below are in SI units. Put $k=qC\ne0$, $\delta B=B-B_g e_\phi$, and $f=q(E+v\times\delta B)$. Project the full Lorentz equation $\dot p=q(E+v\times B)$ on the moving orthonormal frame. Since $\dot e_R=(v_\phi/R)e_\phi$, the two relevant equations are

\[
 \dot p_R=f_R-kv_z/R+p_\phi v_\phi/R,\qquad
 \dot p_z=f_z+kv_R/R,\quad \dot R=v_R,\quad \dot z=v_z.
\]

This computation applies to $p=mv$ or $p=\gamma mv$, including both signs of charge. The logarithmic radial quantity obeys $d(\log(R/R_0)-p_z/k)/dt=-f_z/k$. In the gauge $A_z=-C\log(R/R_0)$, this is minus the comparison field's canonical vertical momentum divided by $k$. Vertical translation need not preserve the vessel. The identity holds locally along any orbit inside it. The corresponding two-component correction gives a bound on excursion toward *any* side of the wall. [Full-particle Lorentz dynamics](https://link.springer.com/chapter/10.1007/978-3-319-18317-6_1)

\[
 G=(R-Rp_z/k,\ z+Rp_R/k),\qquad
 \dot G=\frac1k(-v_Rp_z,\ v_Rp_R+v_\phi p_\phi)
               +\frac{R}{k}(-f_z,f_R).
\]

The first numerator has norm at most $|p||v|$ by Cauchy–Schwarz on the $R,\phi$ entries and $v_R^2\le v_R^2+v_\phi^2$. The endpoint correction has norm at most $R|p|/|k|$. Define $X=(R,z)$, $\eta=\sup |\delta B|/B_g$, $U_E=\sup |E|/B_g$, $W=\sup R|p|/|qC|$, $V=\sup |v|$, and $D=\sup |p||v|/|qC|$ on the tested tube and momentum range. In particular,

\[
 |X(t)-X(0)|\le W_0+W_t+t(D+U_E+V\eta)\le2W+t(D+U_E+V\eta). \tag{1}
\]

The estimate is uniform in the number of visited cells. The endpoint widths depend on the local guide field, and the curvature speed decreases as $1/R_0$. In a pure toroidal guide and the straight limit, the uniform-field gyro-orbit can attain the factor two multiplying the width after half a turn. A strict margin in (1) excludes a first exit from any tested circular subtube. The pointwise estimates are needed only up to that putative exit. Smooth fields and bounded momentum on the compact protected region then give continuation through $t$. No assumption on a bounce period, gyrophase or the number of toroidal transits enters.

## Same-wall field input and launch experiment

On the exact repeated wall, the metric gradient of the period-normalized straight phase is precisely $B_g e_\phi$ after restoring physical units. For the filled harmonic field the finite wall packet and the uniform Neumann estimate give $B=B_g e_\phi+O(\epsilon B_*)$ on fixed inner tubes. The constants refer to the specified Fourier packet. Its coefficients are large. The billion-cell lower bound alone gives no numerical field-error guarantee. For a fixed tolerance, reducing $\epsilon>0$ inside this family achieves it, with $N=\lceil 2^{-37}\epsilon^{-2}\rceil$. [Exact wall and harmonic correction](../2026-12-09-shaped-wall/combined-helical.md) · [Wall size bound](../../../PlasmaLean/Design/ShapedWallSize.lean)

For the nominal two-sheet equilibrium the limiting core radius is $a/\ell\simeq0.96010659$, its center has a transverse offset below $2.72\times10^{-8}\ell$, and its core circulation gives $A_c=1$. The limiting straight core field is uniform axial at every interior point of the displaced round disk. Under the regular free-boundary continuation used to construct this equilibrium, the pulled-back field converges uniformly on every compact inner tube to that limit. In the embedded metric $B_g e_\phi$ converges to the same field. Hence the relative error can be made as small as prescribed on the inner tube and the interfaces converge uniformly to their limiting positions. The circular comparison disks may be centered at the limiting offset. The ideal sheets remain outside all trajectories retained below. This application uses the branch's own magnetic field and its stated continuation hypotheses. [Nominal equilibrium and its assumptions](nominal-eccentric-pulse.md) · [Shape continuation](eccentric-response.md)

Fix the ensemble before tracking orbits. Choose a population region with inner and outer concentric circular toroidal bounds of radii $0.999a$ and $1.001a$ at every toroidal angle. Either use the whole vacuum vessel and $a=\ell$, or the entire named pressure-core region and its limiting radius $a$. Launch positions uniformly in actual three-dimensional physical volume of that region. At each point choose independent isotropic relativistic Maxwell–Jüttner momenta at energy temperature $\Theta$, with no restriction on pitch. Count each species separately. All particles launched at minor radius at most $0.980a$ have distance at least $0.019a$ to the boundary of the protected circular tube. Require the field-error bound on the closed $0.999a$ tube, including every toroidal angle. Integrating $R\,dR\,dz\,d\phi$ on each full circular torus gives a conservative position fraction $g=(0.980/1.001)^2>0.95848$. Use the same circle center for both integrations, including its eccentric shift. A core-only calculation concerns births throughout that core. It does not assign that fraction to births in the annular sheet regions or the whole pressure device. [Thermal momentum law, Eq. 2](https://doi.org/10.1103/PhysRevLett.99.170601)

For mass $m$, write $K=\sqrt{m^2c^4+c^2|p|^2}-mc^2$. On $K\le K_c$ the exact bounds are

\[
 |p|\le\sqrt{2mK_c+(K_c/c)^2},\qquad
 |p||v|=K(K+2mc^2)/(K+mc^2)\le2K_c,\qquad |v|<c.
\]

Here $E=0$ so $K$ is constant for each particle. For a time-dependent or self-consistent field the same kinematic inequality (1) uses actual momentum and electric-field bounds. A nonzero electric field can also do work and change those bounds.

The Maxwell–Jüttner law in $d^3p$ has radial kinetic-energy weight proportional to $(K+mc^2)\sqrt{K(K+2mc^2)}e^{-K/\Theta}\,dK$, by direct differentiation of the expression for $|p|$. Relative to $K^2e^{-K/\Theta}\,dK$ its density ratio is proportional to $(1+mc^2/K)\sqrt{1+2mc^2/K}$, decreasing on $K>0$. Its average above any cutoff is at most its average below, which proves an upper-tail bound after normalization. Weighting both sides by initial kinetic energy preserves this comparison with $K^3e^{-K/\Theta}\,dK$. Consequently for $x=K_c/\Theta$ the omitted number and initial-energy fractions are bounded above, respectively, by

\[
 e^{-x}(1+x+x^2/2),\qquad e^{-x}(1+x+x^2/2+x^3/6).
\]

## A 16-second reference

Take $\ell=2$ m, $B_*=5$ T, $\Theta=10$ keV, $q=\pm e$, $m\le5.01\times10^{-27}$ kg, and $R_0=N\ell\ge2{,}027{,}832{,}620$ m. Then $R\le R_0+2.01$ m on the comparison tubes. Use $e=1.602176634\times10^{-19}$ C and $c=299792458$ m/s. The smaller pressure-core clearance exceeds $0.019\times1.92=0.03648$ m. Both operating cases give a strictly smaller displacement. Fractions in the table are rounded downward. The second fraction counts particles by their initial kinetic energy, conserved in the prescribed field.

| Launch cutoff | Required relative error | Largest endpoint width | Bound on 16 s excursion | Number retained | Initial kinetic energy retained |
| --- | --- | --- | --- | --- | --- |
| 90 keV | $10^{-12}$ | $<0.01501$ m | $<0.03510$ m | $>95.25\%$ | $>93.81\%$ |
| 110 keV | $10^{-13}$ | $<0.01659$ m | $<0.03401$ m | $>95.73\%$ | $>95.37\%$ |

For the second row $D\le220000/(5R_0)<2.17\times10^{-5}$ m/s and $V\eta<3\times10^{-5}$ m/s. The number and energy tail bounds are 0.001211 and 0.004916. The remaining number and energy fractions multiply by $g$ because launch momentum is independent of launch position. The speed, momentum and curvature bounds have all used the same kinetic-energy cutoff. Multiplying the largest ion momentum by the largest electron speed would lose the useful mass-independent curvature estimate.

## What the estimate certifies

Each well-cleared launch stays inside the physical wall, or inside the named current-sheet-free core, at every instant through 16 s. A fixed member with a field-error certificate can be assessed directly with (1), even if its wall is too deformed for the example's $0.1\%$ radius bounds; its actual volumes and clearances then replace the example values. An exposure to Coulomb scattering or a fluctuating electric field must be assessed separately. An impulse $\Delta p$ contributes an extra center jump of at most $R|\Delta p|/|qC|$; summing those jumps gives a deterministic extension for a bounded total impulse. A diffusive collision operator requires a probabilistic transport estimate. The calculation supplies no electron-ion equilibration, pressure profile, heating or fueling ledger, alpha release, or net pulse gain. In particular a thermal launch on the known ideal-MHD core does not produce microscopic carriers for its interface current. The vacuum case supplies test-particle information on that field, with vacuum force balance only. These restrictions differ from the perturbative, self-consistent, dilute Vlasov construction. [Smooth kinetic pulse](smooth-kinetic-pulse.md)

Lean verifies the signed center and logarithmic momentum identities, the curvature and residual norms, the two endpoint widths, the full cylindrical excursion theorem and rounded 16-second displacement checks. The passage from the Cartesian Lorentz equation to the cylindrical component equations, the field-convergence inputs, thermal tail proof, and comparison-torus volumes are derived above. They are outside the Lean module's theorem statements. [FullOrbitPulse.lean](../../../PlasmaLean/Theory/Kinetic/FullOrbitPulse.lean)
