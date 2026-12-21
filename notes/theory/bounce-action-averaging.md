# Averaged estimate for the bounce action: exact vacuum structure, a one-period lemma and the scales on QA2R

**29 November 2026, numbers of 21 December 2026.** The direct drift bound on the QA2R tube was stopped by user decision (N-216). This note opens the averaged estimate. Lean now proves two general pieces: in a vacuum field the drift of a Littlejohn guiding centre changes neither the scalar potential nor the field strength, so the parallel motion is exactly that of a particle on a field line; and an invariant of a frozen flow changes by second order over each frozen period when the frozen forcing has zero mean. The zero-mean identity for the bounce action is not yet proved. A numerical screen (untrusted) gives the sizes on QA2R and shows that the banana precesses toroidally through every phase, so a statement over many bounces cannot rest on one tube. C2 remains open.

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-222` |
| Title | Averaged estimate for the bounce action: exact vacuum structure, a one-period lemma and the scales on QA2R |
| Kind | Proof (general theorems), computation (untrusted screen) and method note; successor of N-216 for clause C2 |
| Addresses | G-10, G-8, Q-35, Q-1; RG.5 item 2 (C2 on the actual field) |
| Depends on | N-206, N-210, N-212, N-213, N-214, N-216; `Kinetic.LabelDrift.rate_vacuum`, `velocity_vacuum`; `AveragedConfinement.displacement_le` |
| Dependency requirement | The Littlejohn equations as a supplied model; the vacuum identities of N-214; the statement of the first-exit theorem with a corrector (`stays_inside_of_correction`, N-206) and of the moving-face theorem (N-212). |
| Produces | Compiled exact parallel dynamics and Hamiltonian form of the label rate; compiled one-period averaging lemma with a chain over periods; sizes of the first- and second-order terms on QA2R (untrusted); the list of what a many-bounce statement needs. |
| Difficulty | The two theorems are routine. The remaining steps are research: the zero-mean identity with differentiability of the action, certified constants in adapted coordinates, and action brackets at every precession phase. |
| Status | General theorems verified (default build). Zero-mean identity: informal argument, not formalized. Scales: numerical observation (untrusted). Many-bounce statement on QA2R: open. |
| Lean evidence | `PlasmaLean/Theory/Kinetic/VacuumParallel.lean` (default build): `inner_field_drift`, `inner_grad_drift`, `parallel_vacuum`, `potential_hasDerivAt`, `strength_hasDerivAt`, `parallel_hasDerivAt`, `reduced`, `reduced_hasGradientAt`, `rate_reduced`, `potential_const`. `PlasmaLean/Theory/Kinetic/PeriodAveraging.lean` (default build; written by a sub-agent, statements, axioms and build checked by the coordinator): `Segment`, `GronwallSegment`, `one_period_of_dist`, `dist_le_gronwall`, `one_period`, `chain`, `chain_gronwall`, `example_rotation`. Standard axioms only. |
| Audit evidence | Not audited. Numerics: `scripts/dommaschk_kam/screen_action_drift.py`, results `scripts/dommaschk_kam/results/action_drift_20261221.json`. |
| Last updated | 21 December 2026 (screen rerun and results recorded; written 29 November 2026) |
| Patched by / Alternatives | None |

## Purpose and scope

N-216 bounds the label of the field line through a guiding centre by charging the whole drift. That bound grows linearly in time and reaches a sixth of a half bounce at the illustrative electron scale. The averaged estimate should use the fact that the radial part of the drift cancels over a bounce. This note states what is exact, what is proved, what the numbers are, and what is missing.

Model: static Littlejohn guiding-centre equations in a vacuum field (a supplied model; no collisions, no electric field). Field for the numbers: QA2R in its model normalization. Units as in N-214: lengths in R₀, time in R₀/v, ε = m v/(|q| B₀ R₀); the illustrative electron (10 keV, 5 T, 10 m) has ε = 6.7·10⁻⁶. The project has not fixed a device scale.

## One tube cannot carry many bounces

**Conditional inference from N-214 and N-216 (arithmetic, not a theorem).** The label of the field line moves across the flux surface by about 55 ε per half bounce (the precession), and this part does not cancel. The tube of N-216 has entrance radius 2.3·10⁻⁴, so an electron at the illustrative scale leaves it after about 0.6 of a half bounce whatever estimate is used. The direct bound charges about 93 ε per half bounce before certified slack, so on this tube averaging could gain a factor of at most about 1.7. The gain from averaging is in the radial direction only, and it becomes useful only with certificates that follow the precession.

## Exact structure in a vacuum field (compiled Lean, default build)

Let B be nonvanishing, differentiable and curl-free at the guiding centre, q ≠ 0. The drift is ((m v∥² + μ|B|)/(q|B|²)) b × ∇|B| (`velocity_vacuum`, N-214).

- **`inner_field_drift`, `inner_grad_drift`.** The drift is orthogonal to B and to ∇|B|.
- **`potential_hasDerivAt`.** If B is the gradient of χ at the guiding centre, then d/dt χ(X) = v∥ |B|.
- **`strength_hasDerivAt`.** d/dt |B(X)| = v∥ b·∇|B|.
- **`parallel_hasDerivAt`.** d/dt v∥ = −(μ/m) b·∇|B|.
- **`rate_reduced`.** For a function L, the label rate of N-214 equals (q|B|²)⁻¹ ⟨∇H_p, ∇L × B⟩, where H_p(y) = p²|B(y)|²/(2m) + μ|B(y)| and p = m v∥/|B| is held fixed (`reduced`, with `reduced_eq_hamiltonian` and `reduced_hasGradientAt`).
- **`potential_const`** (sanity). In a uniform field the potential rate is that of straight motion along the field.

Reading. The three quantities χ, |B| and v∥ change exactly as for a particle that follows the field line; the drift only changes the field line. In coordinates (α, β, χ) with B = ∇α × ∇β = ∇χ the last statement is the canonical system

$$
q\,\dot\alpha=-\frac{\partial H}{\partial\beta},\qquad q\,\dot\beta=\frac{\partial H}{\partial\alpha},\qquad \dot\chi=\frac{\partial H}{\partial p},\qquad \dot p=-\frac{\partial H}{\partial\chi},\qquad H=\frac{p^2|B|^2}{2m}+\mu|B| .
$$

The coordinate form itself is not a Lean statement; Lean has the coordinate-free identities above. No smallness of ε is used. The Dommaschk field is a gradient, so the hypotheses hold for QA2R wherever the field is nonzero.

## One-period averaging (compiled Lean, default build)

Setting: a frozen flow x′ = F(x), a perturbed flow y′ = F(y) + εG(y), a function I with dI·F = 0 along the perturbed orbit. On a segment [a, b] let x be the frozen orbit from y(a), let φ be the frozen forcing (in applications φ(t) = dI(x(t))·G(x(t))) and let Ψ be a primitive of φ with Ψ(b) = Ψ(a).

- **`one_period_of_dist`.** If |dI(y)·G(y) − φ| ≤ ℓ·dist(y, x) and dist(y, x) ≤ δ on the segment, then |I(y(b)) − I(y(a))| ≤ |ε| ℓ δ (b − a).
- **`one_period`.** If F is K-Lipschitz on a set containing both orbits and ‖G‖ ≤ g on the perturbed orbit, Grönwall's inequality gives δ = |ε| g (e^{K(b−a)} − 1)/K, so the change is of second order in ε.
- **`chain`, `chain_gronwall`.** Over consecutive segments, each with its own frozen orbit, the bounds add: |I(y(τ_N)) − I(y(τ_0))| ≤ |ε| ℓ δ (τ_N − τ_0).
- **`example_rotation`** (sanity). A rotation with a slow variable, for every ε.

Hypotheses to keep in view: the solutions, the zero mean of the frozen forcing (Ψ(b) = Ψ(a)) and the constants ℓ, K, g are inputs. The file does not prove the zero-mean identity. The existing `AveragedConfinement.displacement_le` is the continuous form with a corrector on phase space; the present form needs a primitive along one frozen orbit only, which is what a certificate can supply.

## The zero-mean identity (informal, not formalized)

In the canonical form, freeze (α, β). The pair (χ, p) then moves in the one-degree-of-freedom Hamiltonian H(α, β, ·, ·); for a trapped state the orbit is closed with period τ, and J(α, β, E) = ∮ p dχ is its action. Differentiating under the integral gives ∂J/∂α = −∮ ∂H/∂α dt and ∂J/∂β = −∮ ∂H/∂β dt. Along the true orbit d/dt J(α, β, E) = (1/q)(∂J/∂β ∂H/∂α − ∂J/∂α ∂H/∂β), and over a frozen period, with the brackets denoting period averages, this integrates to (τ²/q)(−⟨∂H/∂β⟩⟨∂H/∂α⟩ + ⟨∂H/∂α⟩⟨∂H/∂β⟩) = 0. So with I = J and the frozen flow equal to the field-line motion, the hypothesis `mean` of the lemma holds over each bounce. **Proved informally.** A Lean proof needs the differentiability of J in the labels, including the dependence of the turning points, and Clebsch coordinates (or a coordinate-free substitute using `rate_reduced`).

## Scales on QA2R (numerical observation, untrusted)

`screen_action_drift.py` integrates the vacuum guiding-centre equations from the launch point of N-214 (label 0.474, phase 0, top height band) and evaluates the first-well action J of the field line through the guiding centre. The action evaluation is reproducible to 10⁻¹¹ along one field line (`--selftest`).

All runs are for one launch (label 0.474 between tori C and A, phase 0, top of the height band, mirror field h = 1.06011), integrated on 21 December 2026 with relative tolerance 10⁻¹²; the energy defect stays below 6·10⁻¹⁰. The base action is J₀ = 1.35960. "Radial position" is the position in the half-plane of the current toroidal angle on the ray from the section centre of torus C, scaled so that C is 0 and A is 1 (the gap is about 0.0105 R₀ at phase 0).

**Six bounces, action sampled 24 times per bounce.**

| ε | Oscillation of J in a bounce | J − J₀ at the turning points | Mean toroidal precession per bounce | Bounce period |
| --- | --- | --- | --- | --- |
| 6.7·10⁻⁶ | 4,070 ε (0.027) | −1,940 ε to −2,080 ε | 0.13 to 0.15 rad | 244 to 257 |
| 2·10⁻⁵ | 4,500 ε (0.090) | −1,800 ε to −2,370 ε | 0.43 to 0.45 rad | 244 to 258 |
| 6·10⁻⁵ | 4,650 ε (0.28) | −2,070 ε to −2,830 ε | 1.45 to 1.48 rad | 251 to 274 |

- The birth is at an extreme of the oscillation, so the turning-point values lie about 2,000 ε below J₀. The oscillation is of first order with coefficient about 4,000 to 4,600. The effective expansion parameter of the averaging is therefore about 4,000 ε: 0.027 at the illustrative electron scale and 0.28 at ε = 6·10⁻⁵, where the screen does not support a perturbative statement.
- The mirror points advance toroidally by about 23,000 ε rad per bounce, in the same direction every bounce. A field period (π) takes about 20 bounces at the illustrative electron scale.

**Sixty bounces, radial position sampled 24 times per bounce, action at the 123 turning points.**

| ε | Toroidal advance | Radial position, all samples | Radial position at turning points | J − J₀ at turning points | Bounce period |
| --- | --- | --- | --- | --- | --- |
| 6.7·10⁻⁶ | 9.4 rad (3.0 field periods) | 0.418 to 0.478 | 0.445 to 0.463 | −1,890 ε to −2,720 ε | 244 to 273 |
| 2·10⁻⁵ | 28.5 rad (9.1 field periods) | 0.336 to 0.474 | 0.391 to 0.430 | −1,800 ε to −3,310 ε | 244 to 276 |

- At both scales the guiding centre stays between the two tori at every sample, over three and nine field periods of precession. At the illustrative electron scale it uses about 6 % of the gap and comes no closer than 0.418 to torus C; at ε = 2·10⁻⁵ it uses about 14 %.
- The turning-point action is not constant at the level of the N-206 margin. At the illustrative electron scale it moves over a range of 5.5·10⁻³ (about 830 ε) in 60 bounces, against the margin 9.96·10⁻⁴. It falls by about 500 ε during the first 15 bounces and then fluctuates around −2,450 ε with no visible trend; the radial position at the turning points shows no trend. At ε = 2·10⁻⁵ the range is 0.030 (about 1,500 ε). The range in units of ε grows with ε, so it is not purely of first order. The screen does not separate a phase-dependent first-order term from second-order steps, and it does not decide whether a corrected action is conserved over a precession circuit.
- The section label used in N-214 (the field line followed back to lifted angle 0, projected on the launch line) is not a radial coordinate once the banana has precessed, because the line turns poloidally on the way back. The file keeps it for the six-bounce runs only; the 60-bounce runs record the radial position instead.

Results: `scripts/dommaschk_kam/results/action_drift_20261221.json` (five runs, all samples and turning points).

## What a many-bounce statement needs

1. **The zero-mean identity in Lean**, in a form that fits `PeriodAveraging.Segment`: differentiability of the first-well action in the labels and the derivative formula. The existing action theory (height derivative, flight-time identity) covers the energy direction only.
2. **Constants in adapted coordinates.** ℓ is a Lipschitz constant of dJ·(drift), which contains second derivatives of the action and of the label map. The tube of N-216 gives the label a Lipschitz constant only. A C² tube (second variational equation) or a certified enclosure of the action gradient is needed.
3. **Every precession phase.** The banana moves toroidally through a whole field period. The action brackets on the two faces must hold at every phase (N-212 has the abstract theorem; N-206 certifies one phase window of width 2⁻¹⁸).
4. **A radial window wider than the banana.** The first-order oscillation of J is about 4,000 ε, against the margin 249/250000 of N-206. At the illustrative electron scale the window must be about 30 times wider in action than the certified strip. The two tori of C1 are about 125 strip widths apart, and in the screen the orbit uses about 6 % of the gap between them over three field periods, so there is room in position. Whether the action brackets on the two tori hold at every phase is not tested.
5. **Fixed inputs first** (N-213 and its acceptance rule).

## Reproduction

```bash
lake build PlasmaLean.Theory.Kinetic.VacuumParallel PlasmaLean.Theory.Kinetic.PeriodAveraging
cd scripts/dommaschk_kam
../../.venv-ws/bin/python screen_action_drift.py --selftest
../../.venv-ws/bin/python screen_action_drift.py --eps 6.7e-6 2e-5 6e-5 --bounces 6 --output six.json
../../.venv-ws/bin/python screen_action_drift.py --eps 6.7e-6 2e-5 --bounces 60 --radial-only --output sixty.json
```

The stored results file is the union of these runs (one process per ε; the 60-bounce runs take about 14 hours each on one core, almost all of it in the radial coordinate).

The screen is double precision and unvalidated; the gradient of |B| uses fourth-order differences.

## Open questions

- The screen shows the orbit between tori C and A at every sampled phase. Do the first-well actions on C and on A bracket the orbit's action at every toroidal phase, and with what margin? (Decides whether item 3 is a finite certificate on the present field.)
- Is there a corrected action whose turning-point values are constant to second order over a precession circuit? The uncorrected turning-point values move by about 830 ε in 60 bounces.
- Can the zero-mean identity be proved without Clebsch coordinates, from `rate_reduced` and a flow label?
- Deeper wells have narrower bananas (N-214); which height class should a first population use?
