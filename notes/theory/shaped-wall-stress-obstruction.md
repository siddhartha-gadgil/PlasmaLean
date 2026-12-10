# Which hot equilibria can share the vacuum wall stress?

| Field | Value |
| --- | --- |
| ID | N-228 |
| Kind | Nonexistence theorem and necessary operating bounds |
| Addresses | G-1, G-2, G-4, G-8, Q-30, Q-39 |
| Depends on | N-220 for the reference harmonic field, N-224–N-226 for the annular comparison and N-227 for the actual smooth launch field |
| Dependency requirement | Static isotropic ideal MHD in a bounded Euclidean torus, divergence-free total stress with its boundary traction, and a comparison vacuum field tangent to the wall. |
| Produces | An exact rejection of the smooth launch field as a hot static equilibrium, a broader pressure ceiling and a uniqueness result at fixed vacuum traction and toroidal magnetic flux |
| Difficulty | Realizing an allowable wall response and a smooth current distribution compatible with the rotation, stability and pulse requirements |
| Status | Weak-stress and cut-flux reductions proved analytically. The scalar and integral consequences are formalized from explicit affine stress tests. |
| Lean evidence | WallVirial.horizontal_comparison, pressure_ceiling_of_vertical_bound, excludes_positive_excess, pressure_eq_of_equal_vertical and full_rigidity_of_cut_flux. The weak affine balance and the harmonic cut-domain Green identity are explicit geometric inputs. |
| Audit evidence | Independent checks of the SI normalization, horizontal laboratory coordinates, boundary sign, admissible test field on the full torus and distinct current and magnetic-flux constraints |
| Last updated | 10 December 2026 |

**No nonnegative pressure profile with a hot core can put the N-227 smooth launch field in static ideal-MHD force balance with its actual vacuum collar.** This rejection applies even if the pressure or the particle weights inside are changed while keeping the magnetic field. It is compatible with the smooth field starting a time-dependent kinetic pulse.

Let \(H\) be the harmonic vacuum comparison field in the filled vessel, \(B\) the proposed plasma field, and \(P=p-p_e\) the excess over the constant exterior pressure. For tangent fields their difference in normal force per unit area at the boundary is \(q\,n\), with \(q=P+(|B|^2-|H|^2)/(2\mu_0)\) there. Test their static stress balances with the horizontal dilation \(X=(x,y,0)\) in physical laboratory coordinates. Only the **vertical** field survives the magnetic part. Writing \(Z\) for that fixed vertical direction and \(R\) for distance from the torus axis gives

\[
 2\mu_0\int_\Omega P+\int_\Omega B_Z^2
 =\int_\Omega H_Z^2+2\mu_0\int_{\partial\Omega}q R n_R .
\]

The N-227 compact magnetic addition points purely in the toroidal direction. It preserves \(B_Z=H_Z\) exactly. The candidate also equals the vacuum field in a wall collar with \(p=p_e=0\). Hence \(\int_\Omega p=0\). This argument tests every point of the proposed hot core through its positive volume and requires no small-density or short-time expansion. [Weak-stress derivation and launch-field application](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-stress-virial.md)

Two conclusions extend beyond that candidate.

- **Arbitrary interior, same wall traction.** The mean pressure excess obeys \(2\mu_0\overline P\le\langle H_Z^2\rangle\). On the N-220 family at bounded guide strength, the vacuum vertical component is \(O(\epsilon)\), so any fixed positive mean beta is excluded for sufficiently small wall amplitude under matched traction. At the N-225 plateau pressures the mean tends to about 0.758 MPa. Matching that mean would require at least 1.38 T RMS vertical reference field. This is a necessary reference-field scale. No numerical maximum wall amplitude follows from the order estimate.
- **Same wall traction and same toroidal magnetic flux.** The full dilation \(X=(x,y,z)\) and harmonic orthogonality through a meridional cut give \(6\mu_0\int P+\|B-H\|_2^2=0\). If \(P\ge0\), pressure equals the reference and \(B=H\) almost everywhere. The flux here is the magnetic flux through the cut. The small-net-current criterion constrains a different integral, the circulation around a meridional loop. Matched traction alone permits a change of cut flux. [Full dilation, pressure ceiling and boundary-error estimates](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-stress-virial.md)

The wall **shape** leaves its magnetic stress free to change. In the stepped N-224–N-226 branch the annular vacuum field responds to a moving pressure interface and supplies different wall traction. Its two prescribed winding surfaces and its ideal-wall energy estimate are consistent with this obstruction. That exact branch fails regular Maxwell current closure for a separate reason. [Finite-pressure magnetic surfaces](nominal-winding-and-wall-incidence.md) · [Finite-pulse current closure](sharp-sheets-finite-pulse.md) · [Lean stress and pressure tests](../../PlasmaLean/Theory/Equilibrium/WallVirial.lean)

## A smooth seed that permits the exterior field to respond

The nominal two-sheet cylinder has an exact smooth finite-width replacement at 320.4 kPa core pressure. Choose the two transitions symmetrically in \(u=r^{-2}\) so their first \(u\)-moments equal the original jumps. The radial force equation then preserves the three pressure plateaux and the two equal, opposite integrated axial currents. A positive sign of the middle poloidal field encounters another obstruction on bending and shaping. Each incident helical wall component meets a resonance on the outer pressure ramp of the **centered** reference. The local strict Suydam test allows both exponents of the homogeneous radial response to be negative. The bounded Eulerian pressure perturbation forces this response to vanish, and exterior uniqueness contradicts the imposed first-order wall motion. The ODE reduction and the smoothness and symmetry hypotheses are in the companion proof. A sign reversal removes these particular first-order resonances. An eccentric wall response mixes angular orders, and a static smooth solution on the full shaped device remains open. [Exact finite-width equilibrium and resonance proof](../reasoning/2026-12-10-shaped-wall-equilibrium/smooth-nominal-sheets.md) · [Compiled indicial sign test](../../PlasmaLean/Theory/Stability/Suydam.lean)

With the reversed sign, a different wall harmonic at angular and axial indices \((-1,25)\) drives a second-order resonance. Its coefficient is enclosed strictly above zero. No product of two modes of the prescribed first-order wall packet can generate that harmonic. If the first-order plasma response on the outer interval is confined to the packet sectors plus the permitted zero modes, its second-order equation has no interior source in this sector, and the same boundedness contradiction applies. The support condition is on the plasma response. The enclosure of wall coefficients cannot establish it by itself. [Mode selection, assumptions and exact coefficient replay](../reasoning/2026-12-10-shaped-wall-equilibrium/smooth-nominal-sheets.md)
