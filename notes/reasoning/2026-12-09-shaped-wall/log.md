# Proof record

9 December 2026. The N-218 high-order wells lie inside the central hole of its first invariant barrier. N-219 gives control of interior jets, with the quantitative compatibility of a new well and the earlier twist left open. We are testing a winding-generating wall with a well at a preselected positive radius, bounded on both radial sides. Other investigations test winding on explicit filled walls and bulk thermal escape at fixed aspect ratio.

The two wall primitives and the third-order Neumann error were independently derived. The exact jet-control route and the explicit second-order wall route both put the well in the intervening annulus. The latter route yields the finite Fourier example in the [manuscript](05_final_manuscript.md). The [kinetic calculation](annular-bounces.md) checks all-time continuation, the measured birth window and actual parallel-velocity reversals. The [action test](morse-action-obstruction.md) compares two regular neighbouring wells at the same energy on any leaf through a spatial Morse minimum.

## Reproduction

Run these commands at the root of a checkout containing this note. The packet uses Python 3 with the standard library. The Lean replay uses the repository toolchain and the already compiled dependencies for `PlasmaLean.Theory.Kinetic.CylindricalDrift`.

```sh
python3 -B notes/reasoning/2026-12-09-shaped-wall/computations/finite_packet.py --coefficients
python3 -B notes/reasoning/2026-12-09-shaped-wall/computations/wall_fourier.py --wall
lake env lean notes/reasoning/2026-12-09-shaped-wall/lean/WallEscape.lean
node scripts/generate_handbook.mjs
node scripts/check_site.mjs
```

The finite arithmetic proves that all 39 pivots exclude zero. At \(r_0=1/2\) all 52 exact packet amplitudes are determined by the three specified matrices. The six endpoint checks, the positive Bessel series and convexity establish lower bounds 6 and 27 for the limiting normalized shear on the two chosen collars. The checker also verifies that \(\sqrt2/8\) and \(\sqrt2/2\) lie in their respective winding intervals. It does not run a finite-amplitude KAM validation.

Independent replays with 384-bit and 512-bit dyadics and respectively 128 and 180 Bessel terms agreed on all 52 exported coefficient intervals of width \(2^{-48}\). Applying the wall slope and product identities to those coefficients gives a separate export of the physical radial graph. The handbook check passed for 20 pages, 49 slides and 2,024 local links or search targets.

The Lean file compiled and printed only `propext`, `Classical.choice` and `Quot.sound` for all seven declarations. The main finite-time statement is `PlasmaLean.Kinetic.WallEscape.littlejohn_residence_quadratic`. It uses `GCBirthOrbitOn`, the actual model's Hamiltonian conservation, smooth nonvanishing curl-free field along the orbit, and quantified slope bounds for a scalar height. The directory adds no default-library imports. The moving-boundary estimates, KAM persistence, all-time particle pocket and full Lorentz perturbation arguments remain mathematical proofs in the accompanying notes.
