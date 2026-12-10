# The vacuum guide crosses the inner edge of the pressure layer

| Field | Value |
| --- | --- |
| ID | N-235 |
| Kind | Candidate rejection, pressure-surface condition and first-order repair |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 for the wall and its harmonic modes, N-234 for the pressure profile, magnetic collar and global force tests |
| Dependency requirement | Smooth static scalar-pressure MHD. Use the same physical wall and fixed cell, a fixed collar in the normal tubular neighborhood, and sufficiently small positive shaping amplitude. |
| Produces | A proof that the two-parameter collar fails local static force balance, a two-sided residual order, and the magnetic shape an alternative pressure level must have to first order |
| Difficulty | Producing an invariant matching surface and solving the coupled local equilibrium equations on the resulting layer |
| Status | Pressure tangency at the cutoff and the positive radial series gap are verified in Lean. The Neumann expansion, cutoff argument and application to the actual N-220/N-234 geometry are manuscript proofs. |
| Lean evidence | VacuumPressure.not_balanceOn_of_transverse_profile_lip, Fields.CylindricalWallMode.radial_slope_gap and fitted_amplitude |
| Audit evidence | Flat cutoffs, nonzero boundary Fourier modes, fixed width, shrinking offsets, and the signed-distance convention distinguished |
| Last updated | 10 December 2026 |

**The current-neutral collar in N-234 fails exact static scalar-pressure equilibrium on every sufficiently weakly shaped member with positive amplitude.** It passes all affine force and torque tests. A local test settles this particular candidate: its magnetic field crosses a surface to which force balance requires it to be tangent. This also excludes changing only the two amplitudes in the construction. The pressure and field are the actual functions supplied by the candidate. [Derivation and fixed-width force bound](../reasoning/2026-12-10-shaped-wall-equilibrium/inner-lip-test.md) · [Original candidate](shaped-wall-magnetic-layer.md)

### A local force test survives a flat cutoff

Let \(u\) be distance inward from the material. Let \(d_*\) be the last distance reached by the field correction. At \(u=d_*\) the original vacuum guide \(H\) is restored. On the outer side of this surface the pressure is a function of \(u\) alone. Its derivative is nonzero on a sequence of levels converging to \(d_*\). For the actual cutoff, an interval of constant pressure right before \(d_*\) would force the magnetic cutoff to solve a regular homogeneous first-order ODE with zero final value, contrary to its support.

Taking the scalar product of \(\nabla p=J\times B\) with \(B\) gives \(dp(B)=0\). At each of the regular pressure levels it follows that \(du(B)=0\). Continuity then forces \(du(H)=0\) on the limiting surface. All derivatives of the pressure are allowed to vanish at the limit itself. [Checked pressure-tangency argument](../../PlasmaLean/Theory/Equilibrium/PressureLayerLip.lean)

### The Fourier response decides the test

In dimensionless straight-cell coordinates write the wall as \(r=a+\epsilon w(\theta,s)+O(\epsilon^2)\) and the guide potential as \(s+\epsilon f+O(\epsilon^2)\). The physical wall condition gives \(w_s=f_r(a)\). The inward parallel surface at depth \(d\) inherits the same wall displacement \(w\) to first order. The radial magnetic response at that surface is instead \(f_r(a-d)\). For a packet mode \(A I_j(nr)\sin(j\theta-ns)\) their difference has coefficient

\[
 An\,[I'_j(na)-I'_j(n(a-d))].
\]

The nonzero packet includes modes with \(j=1\). In the positive series for \(I'_1\) its constant term is \(1/2\) and its quadratic term is \(3x^2/16\). Thus \(I'_1(y)-I'_1(x)\ge 3(y^2-x^2)/16\) for \(0\le x\le y\). Other longitudinal frequencies cannot cancel that Fourier coefficient. The actual terminal surface therefore has a transverse field for all sufficiently small positive \(\epsilon\). On the fitted branch the supremum force residual is bounded above and below by positive fixed-width constants times \(\epsilon\). The constants and the threshold amplitude are existential. [Checked radial response](../../PlasmaLean/Theory/Fields/CylindricalWallMode.lean) · [Modified Bessel series, NIST DLMF 10.25.2](https://dlmf.nist.gov/10.25.E2)

**This calculation specifies the shape of a possible repair.** For a matching surface \(r=a-d+\epsilon w_d(\theta,s)+O(\epsilon^2)\), first-order tangency requires \(\partial_s w_d=f_r(a-d)\). Each nonzero longitudinal Fourier coefficient of the material displacement must therefore be multiplied by \(I'_j(n(a-d))/I'_j(na)\). The zero-frequency shape is free at this order. The altered surface satisfies the tangency condition through first order; finding an exact invariant surface or matching to one of the known interior magnetic tori, and solving transverse force balance, remain open. The failure of static equilibrium for the wall-distance profile also leaves a time-dependent finite pulse to be tested against its own transport and stability requirements. [Field-following first-order coefficient](../../PlasmaLean/Theory/Fields/CylindricalWallMode.lean) · [Finite-pulse criteria](../reasoning/2026-12-10-finite-thermal-transport/README.md)
