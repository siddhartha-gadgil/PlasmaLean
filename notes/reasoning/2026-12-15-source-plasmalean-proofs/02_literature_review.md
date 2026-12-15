# Literature review: extraction, source study, techniques, stress tests

Source: `sources/PlasmaLean-proofs.pdf` (SHA-256 `29e49df1…bc76d95`). Page numbers are those
printed in the main report (1–30) and in the Q-30(b) paper ("paper p. 1–12").

## Extraction table

Kinds: **T** complete mathematical proof given in the source; **S** proof sketch; **C**
computer-assisted proof whose checker was not supplied; **L** Lean declaration from elsewhere,
uncompiled here; **D** definition or model; **O** open question or stated limitation.
Verdict: **✓** explicit content re-derived here and correct; **≈** consistent with the project,
not re-derived; **?** unverified.

| # | Claim (in our words) | Locator | Kind | Model, hypotheses, units | Relevance | Verdict |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Three new Lean modules compile against `d7512b7`; 27 audited theorems use only `propext`, `Classical.choice`, `Quot.sound` | p. 1 | L | Lean 4.36.0, pinned deps | Q-37, Q-38 | ? (files not supplied) |
| 2 | Equal actions on (a, H) give L₁(b) = L₂(b) at **every** a ≤ b < H (not only a.e.), for different measure spaces, with plateaus and atoms (`sublevels_eq_of_actions`, in `MirrorSublevelInverse`) | p. 2 | L + T | finite arclength measures, B ≥ a a.e. measurable, J(h) = ∫√(2(h−B)₊) dμ | Q-37(a) | ✓ proof (semicircle identity, dominated convergence); Lean ? |
| 3 | `action_velocity_integral`: ∫_{−M}^{M} J(h − v²/2) dv = π ∫ (h − B)₊ dμ; `ramp_right_limit` | p. 2 | L + T | as 2 | Q-37(a) | ✓ (point-mass case re-derived) |
| 4 | Analytic version: equality on a set accumulating in the common interval suffices (`sublevels_eq_of_analytic_actions`) | p. 2 | L | actions analytic on (a, H) | Q-37(a) | ? |
| 5 | The atom at B = H is invisible: unit masses at 1 and 2 with H = 1 (`ceiling_counterexample`) | p. 2 | L + T | | Q-37(a) | ✓ |
| 6 | Stability: ‖J₁ − J₂‖∞ ≤ ε on [a, H] gives L₁(b) ≤ L₂(b + δ) + 4√2 ε/(π√δ) and symmetrically | p. 2 | T | a ≤ b < b + δ ≤ H | Q-37(a) | ✓ kernel masses and constant |
| 7 | With α-Hölder lengths (constant K) the error is O(K^{1/(2α+1)} ε^{2α/(2α+1)}); the exponent is sharp for finite measures (moving a mass Kδ^α by δ) | p. 3 | T | 0 < α ≤ 1 | Q-37(a) | ✓ exponent; ≈ sharpness |
| 8 | If observed heights start above the floor, equal actions on [a, H] do not force equal lengths: L₁ = t − m + εK, K = (√2/π)(Ad)′ | p. 3 | T | m < a < H, d ∈ C_c^∞((m, a)) ≥ 0 | Q-37(a) | ✓ (layer cake, Beta integral, sign) |
| 9 | Electric guiding-centre model: K + qV conserved for any static V | p. 4 | L + T | Littlejohn, d = b·B* ≠ 0, B ≠ 0 | Q-38 | ✓ symbolic |
| 10 | For V = Φ(ψ) the electric part of ψ̇ vanishes, so `LabelDrift.rate` at the electric orbit gives ψ̇; not for every field-line label, not for distance to the axis | p. 4 | T | flux potential | Q-38, N-213 | ✓ (b × ∇ψ · ∇ψ = 0); ≈ `LabelDrift.rate` |
| 11 | Resonance example in a uniform field with Φ = ωB₀ψ | p. 4 | T | periodic cylinder | Q-38 | ✓ |
| 12 | `flux_excursion`: \|u(t)\| ≤ A K(0)(e^{ct} − 1)/c, c = A\|q\|L | p. 5 | L + T | vacuum, \|∇ψ\|\|∇\|B\|\|2/(\|q\|\|B\|²) ≤ A, Φ L-Lipschitz | Q-38 | ✓ comparison ODE; Lean ? |
| 13 | Definitions `ReferenceArcs`, `MeetsOn`, `Band`, `FluxBand`; for constant voltage `Band` ⇔ `BandContract` | p. 5 | L + D | uses `BandSpec`, `trappedReference` | Q-38, N-213 | ? |
| 14 | `fluxBand_of_energy_boxes`: strict frontier inequality H_birth ≤ e < H on ∂W gives global orbits staying in W (static hypotheses only) | p. 5 | L + T | W bounded open, closure in regular tube, C¹ velocity | Q-38, C2 | ≈ (standard first-exit argument) |
| 15 | `VoltageGraph.slope_feasible_iff`: an L-Lipschitz Φ meeting all edge constraints exists iff every finite cycle has weight ≤ 0; infinite constraint sets allowed | pp. 5–6 | L + T | directed graph on ℝ with slope edges −L\|y − x\| | Q-38 | ✓ proof checked by hand |
| 16 | Convolution with a kernel of width r, 2Lr < δ, gives a smooth profile with the same strict constraints | p. 6 | T | uniform δ > 0 | Q-38 | ✓ |
| 17 | The physical ambipolarity equation Σ q_s Γ_s(ψ) = 0 is not addressed | p. 6 | O | | Q-38 | caveat |
| 18 | Pressure-equality existence: smooth positive T*, n with n T* = d (equilibrium pressure, zero offset), stationary heat equation, 16.22 < T*(0) < 16.44 keV, 0.41 < n < 0.96 (10²⁰ m⁻³), 800–900 MW | pp. 7–8 | C + T | Solov'ev reactor geometry, χ = 0.635, T(1) = 1.35 keV, one fixed reactivity law, local alpha deposition, designed density | Q-10, N-6 | ? (Arb certificate, 51 860 intervals, not supplied) |
| 19 | The original density cannot meet the zero-offset pressure: < 12 kPa vs > 38 kPa at s = 1 | p. 7 | T | `SolovevBand.dens`, T(1) ≤ 1.5 keV | Q-10 | ✓ |
| 20 | Substitution n = d/T and u = U(T), U′ = Φ′/T, removes n from the operator | p. 8 | T | | Q-10 | ✓ |
| 21 | Existence by Schauder with clamped barriers B < D (C¹ piecewise cubics) and a maximum-principle argument at the axis | p. 8 | T + C | | Q-10 | ? (barriers are certificate data) |
| 22 | Exponential attraction \|Z\| ≤ A₀ f e^{−0.00085t} from a certified supersolution f | p. 9 | T + C | n fixed, \|Z\| ≤ A₀ = 0.02 | Q-10, C5 | ✓ rate arithmetic; certificate ? |
| 23 | Relative energy E(t) ≤ e^{−0.0017t} E(0) | p. 9 | T + C | same | Q-10, N-2 | ✓ rate arithmetic |
| 24 | Global existence of the radial scalar evolution (s = \|x\|² on a disk; Krylov–Safonov, Schauder; Lieberman) | pp. 9–10 | S | smooth compatible data, this geometry | Q-10 | ? (standard PDE, not checked) |
| 25 | Exact similarity x′ = rx, B′ = B/r, J′ = J/r², p′ = p/r², n′ = n/r², T′(s,t) = T(s, t/r²); fusion power ∝ 1/r; Lorentz orbits x′(t) = r x(t/r) | p. 11 | T | r = √(2/3) | Q-10 | ✓ |
| 26 | Current obstruction: \|I\| = 3\|A\|V/(2πμ₀L²) for the zero-offset Solov'ev family; > 10.6 MA at L = 10, A = 7/4; > 6.29 MA for any size meeting the fuel and 10 keV floors on 100 m³ | pp. 11–12 | T | V ≥ 1.599 L³, fuel fraction 0.86, zero offset | Q-10, G-1 (C1) | ✓ (Δ*Ψ, Pappus, minimiser 24/55, constants) |
| 27 | The source's field potential equals `RationalStellarator.field (1/4)` | p. 14 | T | | N-213 | ✓ (term by term against `Hnum`) |
| 28 | Dimensionless Littlejohn equations with parallel denominator exactly S (vacuum curl b = b × ∇S/S) | p. 14 | T | vacuum | N-213 | ≈ `LabelDrift.curlb_vacuum` |
| 29 | Covered birth set has Maxwellian mass > 4.6·10⁻¹⁰, > 8·10⁻⁹ of the regular trapped reference | p. 14 | T | 10 keV Maxwellian, stated birth box | N-213 | ✓ arithmetic |
| 30 | Every covered birth makes ≥ 4 transverse parallel-velocity reversals within 53 R₀√(m/Θ); radial diameter < 21.6 mm; hence the stated `BandSpec` satisfies `BandContract` (fraction 10⁻⁹) | pp. 13–17 | C + T | R₀ = 24 m, B₀ = 12 T, static, collisionless, E = 0 | N-213, Q-39, G-10 | ? (`band.py`, 24 960 Arb boxes, not supplied) |
| 31 | Scope: finite-time localisation of a tiny deeply trapped population; no loss bound; does not resolve Q-39 or supersede N-30 | p. 13 | O | | Q-39, N-30 | caveat |
| 32 | Layer cake J = AL/√2 and A²L = π∫L | p. 18 | T | | Q-37 | ✓ |
| 33 | Necessary and sufficient condition: with d = J₁ − J₂ vanishing on [a, H], L₁ − L₂ = (√2/π)(Ad)′ on (a, H], analytic through H; every d ∈ C_c^∞((m, a)) arises | p. 18 | T | continuous profiles, no flat level sets | Q-37(b) | ✓ formula |
| 34 | **Analytic single-well theorem:** equal actions on a set accumulating in (max mᵢ, H) force m₁ = m₂ and equal sublevel lengths at every height | pp. 18–19 | T | real-analytic profiles, one interior minimum, no other stationary points | Q-37(b), N-217 | ≈ (argument sound on reading) |
| 35 | At nondegenerate maxima J(H + t) = U(t) + V(t) log\|t\|; closed form of I₀ and recurrence for Iₙ | p. 19 | T | analytic | Q-37(b) | ✓ |
| 36 | Multiple-well continuation in two cases (common minimum value; pairwise distinct interior critical values in a connected family) | pp. 20–21 | T | analytic, nondegenerate | Q-37(b) | ? |
| 37 | **Action-to-rank obstruction:** exact equal actions on a C¹ invariant torus with a minimal peak section force rank D(q, p, w) ≤ 2 on the torus, so R(B) = 0 there; with `VacuumField.rank_dense`, no positive-volume union of such tori in an exterior vacuum region; only finitely many in a compact set (Bierstone–Milman) | pp. 21–22 | T | exterior of a ball, O(\|x\|⁻³) decay, one torus with `IotaOnTorus` | Q-37(b), Q-40, N-219 | ≈ (uses compiled `rank_dense` as stated) |
| 38 | Smooth current-carrying realisation: exact equal actions for all labels on one torus above height a, different below | pp. 22–23 | T | C^∞, solenoidal, current-carrying, not C1 | Q-37(b) | ✓ monotonicity constant; ≈ rest |
| 39 | Analytic approximations have arbitrarily small upper-band action variation with a definite variation below | p. 23 | S | | Q-37(b) | ? |
| 40 | Regional lower bound δ ≥ c* r² for the three weak-QS residuals on a ball where det D(q, p, w) ≠ 0 and p ≠ 0; c* = min(k/2, k³/(128CU²)); order r² is optimal | pp. 23–24 | T | C¹ generator with m₀ ≤ \|ξ\| ≤ M₀, no derivative bound | N-219, Q-40 | ✓ constant; ≈ argument |
| 41 | Degenerate analytic single wells: same conclusion without Morse hypotheses (fractional powers, c_β = Γ(β)Γ(−γ)/Γ(−1/2) = B(β, 3/2)/sin πγ) | pp. 25–26 | T | finite-order critical points | Q-37(b) | ✓ c_β identity; ≈ rest |
| 42 | Peak section from equal actions of all shallow wells (circles of global maxima, cyclic return, minimal even power) | pp. 27–28 | T | compact smooth torus, X²b ≠ 0 where Xb = 0, dense orbits | Q-37(b) | ? |
| 43 | QA2R: δ ≥ 5·10⁻¹⁵ r² at x* = (1, 0, 1/32), 0 < r ≤ 10⁻⁵, 1/2 ≤ \|ξ\| ≤ 2 | pp. 29–30 | C + T | exact Dommaschk QA2R field | N-219, Q-25 | ✓ arithmetic chain and mollifier moments; field enclosures ? (`qa2r_residual.py` not supplied) |
| 44 | **Theorem 1 (Q-30(b)):** for large N, nested real-analytic tori with vacuum fields in core and shell, constant-pressure plasma with \|X\|² − \|Y\|² = 2p (surface current), prescribed Diophantine transforms in (1/4, √2/5) on zero-current tori, a fixed passive wall at r ≈ h, and 2δW ≥ (s²/160)‖η‖²_{H^{1/2}_L} | paper pp. 1–2 | T | s ∈ (0, 1/4], c/b Diophantine, 1 < h < 1 + s/16, ideal MHD, fixed fluxes | Q-30(b), G-4 | ? (long KAM and elliptic proof) |
| 45 | Lemma 1: local analytic invariant circles for exact twist maps at a fixed Diophantine frequency | paper p. 2 | T | after Figueras–Haro–Luque Thm 2.6 | Q-30(b) | ≈ (standard) |
| 46 | Sheet current 2πaBᵢ(√s + o(1))/μ₀ ≈ 10 MA at a = 1 m, Bᵢ = 5 T, s = 4/25; a 100 kA cap needs √s < 0.004, β < 4·10⁻⁶ | paper pp. 1–2 | T | | Q-30(b), C1 | ✓ |
| 47 | Cylinder bound E″ ≥ (s²/80)‖η‖² **without special functions**: Dirichlet test functions r^M (core) and 1 (shell) give exactly the multiplier lower bounds supplied as `hp`, `hn` in `CylinderInterfaceGap.nonaxisymmetric_floor` | paper pp. 6–7 | T | Fourier reduction, Cauchy–Schwarz in cylindrical components | Q-30(a), N-44 | ✓ (both integrals, wall budget) |
| 48 | Period-independent transfer, uniform local minimum E_N(η) − E_N(0) ≥ (s²/640)‖η‖² for ‖η‖_{C¹} < ρ, small-height L² gap with unrestricted slopes | paper pp. 7–12 | T | N ≥ N₀ independent of period | Q-30(b) | ✓ one algebraic identity; ? rest |
| 49 | Scope: no effective aspect ratio, no prescribed boundary, no zero current across the sheet, no foliation, no nonlinear dynamics | paper p. 2 | O | | Q-30(b) | caveat |

Counts: 49 rows, of which 46 are claims and 3 are scope statements (17, 31, 49). Of the 46
claims, 30 were checked: 23 correct in full (2, 3, 5–12, 15, 16, 19, 20, 25–27, 29, 32, 33, 35,
46, 47) and 7 correct in their checked parts only (22, 23, 38, 40, 41, 43, 48). 16 are
unverified: 5 consistent with the project (14, 28, 34, 37, 45) and 11 depending on unsupplied
files or long proofs not checked (1, 4, 13, 18, 21, 24, 30, 36, 39, 42, 44). None is incorrect.

## Source study

### Q-37(a) (claims 2–8)

- **Core idea.** Add a velocity coordinate: integrating J(h − v²/2) over v turns the square-root
  action into the ramp P(h) = ∫(h − B)₊ dμ, whose right derivative is the sublevel length. This
  replaces the Abel-transform injectivity argument of N-217 by Fubini plus dominated convergence,
  and gives pointwise (not a.e.) equality.
- **Hypotheses.** Finite measure and bounded speed justify Fubini; right continuity of L gives the
  pointwise statement; the floor a must be below or at ess inf B (claim 8 shows what fails
  otherwise); the ceiling atom is invisible (claim 5).
- **Weakening.** Equality on a set with an accumulation point suffices only under analyticity
  (claim 4); without it, claim 8 gives counterexamples supported away from the observed band.
- **Relation to the project.** Our `MirrorSublevelAction.action_eq_of_sublevels` is the forward
  direction; the converse is Q-37(a). The source's Lean is not available here; the proof is short
  and fits the existing module (Mathlib has `MeasureTheory.integral_prod`, dominated convergence).

### Q-38 (claims 9–17)

- **Core idea.** Energy conservation with K + qV makes electrostatic confinement a static
  problem: a strict energy barrier on the frontier of a phase box traps every orbit (claim 14),
  and feasibility of one voltage profile for all species and boxes is a longest-path condition
  on a graph (claim 15).
- **Hypotheses.** Static Φ(ψ); regular phase tube (B ≠ 0, d ≠ 0); the box closure must be
  regular. Claim 10 depends on Φ being a function of the flux label; for a general field-line
  label the electric drift does contribute.
- **Limits.** The voltage need not satisfy ambipolarity (claim 17); a positive cycle only rules
  out this certificate, not confinement.

### Q-10 (claims 18–26)

- **Core idea.** Make the density a design variable: with n = d/T the pressure constraint is
  built in and the steady equation becomes a scalar semilinear ODE in u = U(T), solvable by
  Schauder between certified barriers.
- **Main caveat.** This changes the problem the project posed: `SolovevBand` fixes the density
  `dens s = 0.9(1 − 0.8 s)/(1 − 0.3 s)` and allows an offset Δ. Claim 19 shows that this fixed
  density cannot meet the zero-offset pressure. Claim 26 then shows the whole zero-offset family
  carries more than 6.29 MA, so it fails the low-current target of C1 whatever the size.
- **Technique worth reusing.** The current identity I = 3|A|V/(2πμ₀L²) (Grad–Shafranov plus
  Pappus) with a volume lower bound is an elementary, Lean-ready obstruction.

### N-213 (claims 27–31)

- **Core idea.** A rotating-pair amplitude A = √(U² + Y²) with a shift σδ that cancels the drift
  term gives two-sided Grönwall bounds on the bounce amplitude; a local field-line label L and
  the energy identity confine the box; the radial diameter comes from a conserved combination
  Z = (H + u²/2)/s − J.
- **Status.** The first positive instance of `BandContract` claimed for a project field, but only
  through an unsupplied Arb checker, and for a population of relative mass ~10⁻⁸.

### Q-37(b) (claims 32–43)

- **Core idea.** Analyticity propagates action equality downward: across nondegenerate (and,
  in the appendix, degenerate) critical heights the action has convergent expansions in
  integer and fractional powers and t log|t|. Equality above forces equality of the singular
  coefficients, hence of the analytic germs below.
- **Consequence.** In the analytic single-well case a strict "shallow-only" omnigeneity is
  impossible (claim 34). This qualifies the smooth construction behind N-217 (Helander et al.
  §3): that construction needs non-analytic or multi-well data. Claim 38 shows the smooth case
  is realizable, with current.
- **Link to compiled work.** Claim 37 combines exact action equality with our compiled
  `VacuumField.rank_dense` (N-219): exact field-line-action partial omnigeneity cannot fill a
  positive volume of an exterior vacuum region.
- **Claim 40** is a regional version of `QSRank.abs_rankForm_mul_norm_le_max` (pointwise) and
  is close in spirit to `QSBallEstimate` (Remark [ball], N-219): mollification avoids any
  derivative bound on the generator.

### Q-30(b) (claims 44–49)

- **Core idea.** Work with the divergence-free flux density, whose energy has a
  period-independent inverse bound; build interface, fields and wall together by fixed-frequency
  KAM (Lemma 1) for the core, a Hamilton–Jacobi trace at the prescribed jump, an analytic
  Cauchy–Kovalevskaya collar and a KAM wall.
- **Main caveat.** The pressure jump carries a surface current of order 2πaBᵢ√s/μ₀ (≈ 10 MA at
  reactor scale), so the family conflicts with the low-current target unless s is tiny.
- **Lean-ready by-product (claim 47).** The Dirichlet test functions r^M and 1 reproduce exactly
  the supplied hypotheses `hp` and `hn` of `CylinderInterfaceGap.nonaxisymmetric_floor`; they
  replace the Bessel and Neumann-impedance inputs by elementary integrals, leaving only the
  Fourier energy reduction as a model step.

## Proof techniques (registry names from `plasmalean-proof-techniques`)

| Result | Technique |
| --- | --- |
| Q-37(a) recovery | universal construction by an added variable (Fubini), then density and dominated convergence |
| Q-37(a) stability | bounding: kernel-mass estimates, optimisation of a free scale δ |
| Q-37(a), Q-37(b) counterexamples | construction of examples with a prescribed transform |
| Q-37(b) analytic continuation | local expansion and identity principle (analytic continuation across singular heights) |
| Q-37(b) rank obstruction | local obstruction + density (analytic zero sets are null) + compactness (finiteness via semianalytic components) |
| Q-38 confinement | invariants and barriers (energy box, first-exit time) |
| Q-38 voltage feasibility | algorithm correctness (longest-path potential; cycle condition) |
| Q-10 existence | comparison and barriers + fixed point (Schauder) + finite certificates |
| Q-10 stability | energy principle and coercivity (relative energy, supersolution) |
| Q-10 current obstruction | bounding with an explicit identity (Pappus) and one-variable optimisation |
| N-213 orbits | finite certificates (interval boxes) + Grönwall + perturbation margins |
| Q-30(b) gap | energy principle and coercivity; KAM (Newton scheme with Diophantine losses); variational test functions |

No technique missing from the registry was found; "variational test functions for a lower
bound on a Dirichlet-to-Neumann multiplier" is an instance of the energy principle.

## Stress tests

| Claim | Test | Classification |
| --- | --- | --- |
| 2 (pointwise recovery) | degenerate cases: atoms, plateaus, different spaces, floor above ess inf | plausible (claims 5 and 8 mark the exact boundary) |
| 14 (energy boxes) | closure touching a singular point (B = 0 or d = 0) | needs_extra_hypotheses (the source states regular closure) |
| 18 (pressure equality) | is it the project's Q-10? the density is designed, not the fixed `dens` | needs_extra_hypotheses: answers a modified Q-10 |
| 26 (current obstruction) | nonzero offset Δ, or exterior compensating current | known_or_near_known; the source states it covers only the zero-offset family |
| 30 (band instance) | population mass ~10⁻⁸ of the reference: does it meet a physical C2? | plausible as mathematics; physically negligible (the source says so) |
| 34 (analytic single well) | drop analyticity → claim 38 counterexample | plausible; analyticity is necessary |
| 37 (action-to-rank) | single torus, approximate actions, current sheets | plausible; the source lists these as not excluded |
| 44 (Q-30(b) theorem) | zero-current requirement of C1 | needs_extra_hypotheses for C1 (sheet current ≈ 10 MA) |
| 47 (cylinder multipliers) | compare with the Lean hypotheses | plausible; exact match |
