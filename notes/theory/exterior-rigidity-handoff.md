# Assessment: "Exterior rigidity" (illustrated manuscript) and its formalization handoff (18 December 2026)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-221` |
| Title | Source assessment of the illustrated exterior-rigidity manuscript and its handoff brief; formalization plan |
| Kind | source assessment |
| Addresses | `Q-40`, `Q-25`; `G-10` |
| Depends on | N-219 (`VacuumField.exterior_rigidity_of_exists_ne`, `VacuumField.rank_rigidity`, `VacuumField.exists_ball_weakQS_of_rank`, `VacuumField.rankForm_eq_zero_of_weakQS`, `VacuumField.ball_estimate`, `PoleJet.iota_eq_zero_of_rotation`, `VacuumField.exterior_iota_zero_about`, `VacuumField.rank_dense_about`, `QSRank.abs_rankForm_mul_norm_le_max`, `DommaschkQA2R.rank_interval`, `DommaschkQA2R.sharp_value`, `Potential.currents_density`, `QSLinear.strong_to_weak`); `ODEGlobal.exists_global`; `LoopSolidTorus.fieldLine_mem_halfPlane` |
| Dependency requirement | the compiled statements named, read with their hypotheses, to match the manuscript's quantifiers |
| Produces | the mapping of the manuscript's numbered results to Lean; a work plan for the new results (Theorem 1.2, Corollary 4.1, uniform Proposition 5.3, general formula of Proposition 5.2); the topological inputs located in TauCeti |
| Difficulty | routine for assembly; hard for Theorem 1.2 (orbit closure and homology of the embedded torus) |
| Status | items 1–6 compiled, including the homological classification `±μ`/`±λ` of Theorem 1.2 and both branches of Corollary 4.1; branch `exterior-rigidity-handoff` |
| Lean evidence | `Theory/Fields/ExteriorPaper`, `ExteriorTorusPaper` (on demand); `RankSharpGeneral`, `QSBallScaling`, `QSBallSharp`, `TorusFlow`, `EmbeddedMagneticTorus`, `ExteriorOrbitPeriod`, `ExteriorFieldLines`, `ExteriorWinding` (default build); see "Progress" |
| Audit evidence | axiom audits (default and heavy) pass, standard axioms only; hidden-assumption check in "Progress" |
| Last updated | 18 December 2026: created; items 1–4, 6 and part of 5 compiled |

## Provenance

| Source | Supplied | SHA-256 |
| --- | --- | --- |
| `sources/ExteriorRigidity-illustrated.tex` — S. Gadgil and V. P. Pingali, *Exterior vacuum magnetic fields cannot be exactly quasisymmetric and twisted*, illustrated manuscript (22 pages), "final version modulo formalization details" | by the user, 18 December 2026 | `59e21c8be5f81cba463047b429be653a57785d8c7edff4ddc29b3be899b30548` |
| `sources/PlasmaLean-handoff.pdf` — "Exterior rigidity in PlasmaLean: brief for Claude", implementation notes dated 17 December 2026 (9 pages); pins paper revision `d7512b7a` and inspected main `03428ccf` | by the user, 18 December 2026 | `09476ad90f222daae2562084f9f4f9d985511f2c1069e7d07a96fe7b337532a0` |

The sources are private and are not committed. The brief instructs: work on a separate branch, keep
the old theorem names and add new declarations for stronger statements, split the orbit proof from
the homology argument, and do not change the manuscript to fit existing Lean hypotheses.

## What the manuscript states and where it stands in Lean

| Manuscript | Claim (in our words) | Lean now | Work |
| --- | --- | --- | --- |
| Thm 1.1 (`rigid`) | an exterior vacuum field weakly QS on an open `U` has a unit `a` and `c` with `[K, B] = 0`, `K · B = 0` on `D`, `K = a × (x − c)` | `VacuumField.exterior_rigidity_of_exists_ne` (`a ≠ 0`; on demand, `ExteriorRigidityFull`) | normalise `a` (both identities are linear in `a`) |
| Prop 2.1 (`rankzero`) | weak QS on `U` ⇒ `R(B) = 0` on `D` (no decay) | `VacuumField.rankForm_eq_zero_of_weakQS` | cite |
| Thm 2.2 (`rankrig`) | `R = 0` on one open set ⇒ rotation; and weak QS on a ball inside **every** open `W ⊆ D` | `VacuumField.rank_rigidity`; `exists_ball_weakQS_of_rank` | assemble the universal quantifier over `W` |
| Prop 2.3 (`currents`) | Biot–Savart fields of compactly supported currents are exterior fields | `CurrentMeasure` route and `Potential.currents_density` (15 December) | cite both |
| Prop 2.4 (`strong`) | strong QS ⇒ weak QS | `QSLinear.strong_to_weak` (keep `StrongNormalize`, `UsualStrong` apart) | cite |
| §3, App. A | the multipole proof via a meridian-plane variation | Theorem 1.1 is proved by a different route (harmonic modes at a real pole) | keep; port Lemma 3.5 separately only if wanted |
| Def. (1.4), Thm 1.2 (`twist`) | on an embedded magnetic torus `T ⊂ D` without zeros, every line is closed, all lines share one class, which is `±μ` (no transform) or `±λ` (transform 0); `V ⊂ D` forces `±λ` | closure, common class `k ≠ 0` in parameter coordinates, uniqueness of lines, transform `k₁/k₂` or none: `MagTorus.closed_field_lines`, `closedWinding_of_rotation` (default); with the rotation from Thm 1.1 or 2.2: `VacuumField.exterior_torus_classification`, `VacuumField.rank_torus_closed` (on demand); the classification `±μ`/`±λ` and `V ⊂ D ⇒ ±λ`: `MagneticTorus.torus_classification` (default), `VacuumField.exterior_torus_lines_classified`, `VacuumField.rank_torus_lines_classified` (on demand) | the torus is the boundary of a smoothly embedded solid torus (`SolidTorusMap Ψ`) |
| Cor 4.1 (`dense`) | one line that never closes or winds nontrivially both ways ⇒ `{R ≠ 0}` open and dense in `D` | never-closing branch: `VacuumField.rank_dense_of_never_closes`; branch `p ≠ 0`, `q ≠ 0`: `VacuumField.rank_dense_of_mixed_class` (both on demand) | `(p, q)` are coordinates in TauCeti's preferred basis of the class traced up to any return time |
| Thm 5.1 (`point`) | QA2R: `0.194678178521 < R(B)(x_*) < 0.194678178522` | `DommaschkQA2R.rank_interval`, `no_QA2R_patch`, `no_QA2R_strong_patch`, `no_QA2R_usual_strong_patch` | cite |
| Prop 5.2 (`quant`) | the sharp pointwise constant `μ_*`; general formula `min_{|v|=1} ‖Mv‖_∞ = 1 / max_σ |M⁻¹σ|` | `sharp_value`, `sharp_interval` (declared in `DommaschkQA2RRank`); adjugate bound `QSRank.abs_rankForm_mul_norm_le_max` | **new**: the general formula for every invertible 3 × 3 matrix; correct App. C.4 citations |
| Prop 5.3 (`ball`) | uniform `δ ≥ c ρ²`, `ρ = min(r, 1/(2L))`, and an affine–quadratic pair attaining order `r²` | `VacuumField.ball_estimate` with a constant depending on `r` | **new**: weighted lemma, scaling, sharpness witness |
| App. B | identification of the QA2R field with Table 1 | `field_eq_paper`, `DommaschkQA2RAppendix` | cite |

## The new mathematics and its inputs

**Every line closes (brief p. 4).** The brief replaces the manuscript's Sard argument by three closed
one-forms `β = B♭`, `γ = K♭/|K|²`, `η = (B × K)♭` near `T`, local primitives that straighten
`X = B/|B|²` and `K` simultaneously, a translation formula along finite chains of charts, one return
from a maximum of the height `a · (x − c)`, and propagation by connectedness to a common least
period. This uses only vacuum, the two rotation identities and compactness; it needs flows, the
inverse function theorem and `ODEGlobal.exists_global`.

**Which way a closed line winds (brief p. 5).** The innermost orbit is found by minimising
`m(x) = max_{0≤t≤A} a · (Φ_t(x) − c)`; its planar disc lies in one half-plane, misses `T` by the
maximum principle for an affine function, and so lies in `V` or in `E`. This needs:

- the Jordan disc of a smooth planar circle;
- `H₁` of the torus, solid torus and exterior, the kernels `Zμ`, `Zλ` and the fact that they form a
  basis (Mayer–Vietoris with collars);
- primitivity of an essential simple closed curve on a torus;
- the passage from "a closed one-form has positive period on `C`" to "`C` is nonzero in `H₁(T)`".

Mathlib lacks most of this, but **TauCeti** (already a dependency, `v4.36.0`, rev `d91980bdc`)
supplies:

| Need | TauCeti |
| --- | --- |
| Jordan disc | generalized Schoenflies: `IsLocallyFlat.exists_homeomorph_filledHull_range_closedBall`, `isPathConnected_filledHull_sdiff_range`, `frontier_filledHull_sdiff_range` (`Topology/Schoenflies/NormedSpace`) |
| smooth ⇒ locally flat | `Geometry/Manifold/LocallyFlat/Smooth` |
| separation | Jordan–Brouwer, `natCard_connectedComponents_sphere_compl_range_eq_two` (`AlgebraicTopology/Singular/JordanBrouwer`) |
| Mayer–Vietoris | `AlgebraicTopology/Singular/MayerVietoris/Basic` (exactness, naturality), `Excisive` |
| `H₁(T) ≅ ℤ²` with `(p, q)`-curves | `circleProdFirstHomologyEquiv`, `circleProdFirstHomologyEquiv_torusCurve` (`AlgebraicTopology/Singular/Torus/FirstHomology`) |
| collars | `IsCollar`, `IsCollar.isIso_singularHomologyMap` (`AlgebraicTopology/Singular/Collar`) |

Still to be written here: `H₁(V) ≅ ℤ` by homotopy invariance, `H₁(E) ≅ ℤ` and the basis property by
Mayer–Vietoris, primitivity of essential simple closed curves on a torus, and a period map from
loops to integrals of closed one-forms. With TauCeti the manuscript's own homological definition of
`μ`, `λ` can be used, so no substitute invariants are needed. The Schoenflies and torus-homology
modules are not yet built locally; their first build runs alone (laptop budget), and they are
imported only by the winding modules, so that the orbit-period proof and the ball estimates stay
light.

**Uniform ball bound (brief p. 6).** Extract from `QSRank.ball_estimate` the weighted lemma for a
bump of mass one supported in `K ⋐ B_ρ(x₀)` with weight `≤ M₀`; rescale a fixed bump,
`χ_ρ = ρ⁻³ χ((x − x₀)/ρ)`, so `M₀ = O(ρ⁻⁵)` and `vol K = O(ρ³)`. The sharpness witness is the
explicit linear map `A = A₁ − (tr A₁) n ⊗ n` of the brief, with `ξ = v + A y`,
`ψ = −F₀ · y − ½ y · DF₀ y`.

## Checks made in this assessment

- Every existing declaration named by the brief was found under the stated name (`rg`), on main at
  `03428ccf`, the brief's inspected revision.
- The statements of Theorems 1.1, 1.2, Corollary 4.1 and the definition (1.4) were read in the
  manuscript and match the brief.
- The general formula of Proposition 5.2 is now compiled (item 2).
- The orbit-closure argument as formalized (item 4) uses no transversality of the half-plane to
  `T` and no Sard theorem; it works on the parameter plane of the torus (below). The winding step
  was not formalized, so the brief's transversality remark for it remains unchecked.

## Plan (branch `exterior-rigidity-handoff`)

1. Assembly: normalised Theorem 1.1; Theorem 2.2 with the quantifier over every open `W`.
2. Proposition 5.2, the general formula for every invertible `3 × 3` matrix.
3. Proposition 5.3: weighted lemma, scaling (`QSBallScaling`), sharpness (`QSBallSharp`).
4. Theorem 1.2, orbit closure (`ExteriorOrbitPeriod`), independent of homology.
5. Theorem 1.2, winding (`EmbeddedMagneticTorus`, `ExteriorWinding`) on TauCeti.
6. Corollary 4.1 (`rank_dense_of_bad_orbit`), `exterior_torus_classification`, the build log, axiom
   audit and the report the brief requests (types, axioms, revision, remaining gaps).

## Progress

- **18 December 2026, items 1–2 compiled** (standard axioms only):
  - `Theory/Fields/ExteriorPaper` (on demand; in `scripts/check_axioms_heavy.lean`):
    `VacuumField.exterior_rigidity_unit` (Theorem 1.1 with `‖a‖ = 1`),
    `VacuumField.rankForm_eq_zero_of_open` (`R(B) = 0` on one nonempty open set continues to `D`),
    `VacuumField.rank_rigidity_unit`, and `VacuumField.rank_theorem` (Theorem 2.2 as printed: the
    rotation, and a weakly quasisymmetric ball with `C²` flux inside **every** nonempty open
    `W ⊆ D`).
  - `Theory/Fields/RankSharpGeneral` (default build): `RankJet.isLeast_muOf_general`, the general
    formula of Proposition 5.2, `min_{|u|₂ = 1} max_k |r_k · u| = 1 / max_{σ ∈ {±1}³} |N σ|₂` for
    every invertible `3 × 3` matrix, via `exists_vertex_ge` (a convex function on a cube is
    maximised at a vertex). `RankSharp.isLeast_muOf` is the case where the maximum is at `𝟙`.
  - For the manuscript's Appendix C.4: `sharp_value` and `sharp_interval` are declared in
    `Design/DommaschkQA2RRank`; `rankWeight_interval` and `rank_div_weight_interval` in
    `Design/DommaschkQA2RConstants`.
- **18 December 2026, item 3 compiled** (Proposition 5.3, default build, standard axioms only):
  - `Theory/Fields/QSBallScaling`: `BallData.weighted_estimate` (the last step of `ball_estimate`
    for any bump of mass one supported in `K ⊆ B̄_ρ(x₀)` with `ballWeight ≤ M₀` on `K`:
    `1 − Lρ ≤ M₀ vol(K) δ`); the rescaled bump `chiR x₀ ρ = ρ⁻³ χ₀((· − x₀)/ρ)` with
    `integral_chiR` and `norm_iteratedFDeriv_chiR_le` (`‖D^j χ_ρ‖ ≤ ρ^{-3-j} C`); `weight_le` (on a
    compact set, `ballWeight B χ ≤ W (|χ| + ‖Dχ‖ + ‖D²χ‖)` with `W` independent of `χ`, from the
    Leibniz bound `norm_iter_smul_le`); and **`uniform_ball_estimate`**: for `B` smooth near `x₀`
    with `B(x₀) ≠ 0`, `R(B)(x₀) ≠ 0`, there are `c, r₀ > 0` such that for every `0 < r ≤ r₀`,
    every `C¹` pair on `B_r(x₀)` with `|ξ(x₀)| = 1`, `ξ` `L`-Lipschitz, every common error bound
    `δ` on `B_r(x₀)` and every `0 < ρ ≤ r` with `Lρ ≤ 1/2`, `δ ≥ c ρ²`.
    `uniform_ball_estimate_min` takes `ρ = r` for `L = 0` and `ρ = min(r, 1/(2L))` otherwise
    (the two cases are separate because `1/(2·0) = 0` in Lean); `VacuumField.uniform_ball_estimate`
    is the vacuum form. The pair need only be `C¹` (the manuscript says smooth).
  - `Theory/Fields/QSBallSharp`: **`sharp_pair`** and **`sharp_ball`**: if `B` is smooth near
    `x₀`, `B(x₀) ≠ 0`, `(∇ · B)(x₀) = 0` and `∇q(x₀) ≠ 0`, the brief's affine generator
    `ξ = v + A(x − x₀)` (`sharpA`) and quadratic `ψ` have `∇ · ξ = 0` and the other two errors
    `≤ C r²` on `B_r(x₀)` for all small `r`, with `ξ` `‖A‖`-Lipschitz and `|ξ(x₀)| = 1`. Inputs:
    `sharpA_apply_b` (`A b = J v`), `inner_g_sharpA` (`Aᵀ g = −H v`), `divOp_sharpA` (`tr A = 0`),
    `curlOp_cross_affine` (`curl(B × ξ)(x₀) = (tr A) b − (tr J) v + J v − A b`), and a second-order
    Taylor bound `taylor_two`. Only `(∇ · B)(x₀) = 0` is used, not `curl B = 0`. `v` is chosen
    orthogonal to `g` and `Hb + Jᵀg` (`= ∇p(x₀)`), so `p` itself is not needed. As the brief notes,
    the witness has a fixed Lipschitz constant `‖A‖`; it does not claim sharpness for every small
    prescribed `L`.
- **18 December 2026, item 4 compiled** (Theorem 1.2, closure; default build, standard axioms only).
  The orbit proof is separate from the homology argument, and works on the parameter plane `ℝ²` of
  the torus rather than with charts on `T`:
  - `Theory/Fields/TorusFlow`: the flow of a `ℤ²`-periodic `C¹` field on `ℝ²` (Picard–Lindelöf,
    global by periodicity), its group law, Lipschitz bound and continuity; primitives with unit or
    zero derivative along the flow; the return sets `Fix s = {p | Φ_s p − p ∈ ℤ²}`; and
    `common_period`: if every `Fix s` is open, `U` grows at unit rate and one point returns at a
    nonzero time, then all points return exactly at the multiples of one `A > 0` (discrete
    subgroups of `ℝ` are cyclic).
  - `Theory/Fields/EmbeddedMagneticTorus`: `MagneticTorus D B F`, a doubly periodic `C²`
    immersion `F : ℝ² → ℝ³`, injective mod `ℤ²`, with image in `D`, `B` tangent and nonzero on
    it. The pull-back `wX` of `X = B/|B|²` is a periodic `C¹` field. Closed forms pull back to
    exact forms on `ℝ²` (`exists_primitive_pullback`).
  - `Theory/Fields/ExteriorOrbitPeriod`: `RotationSymmetry D B a c` (vacuum, `a ≠ 0`, `[K, B] = 0`,
    `K · B = 0` on `D`). The steps are:
    - the torus misses the axis (`rot_ne_zero`);
    - each line stays in its plane through the axis (`plane_invariant`);
    - `β = B♭` and `η = (B × K)♭` have global primitives `U`, `H` on the parameter plane; `U` grows
      at unit rate along `X` and `H` is conserved;
    - `η = 0` at a maximum of the height `⟪a, F⟫` and along its line (`etaT_flow_eq_zero`);
    - `(U, angle in the plane)` are local coordinates where `η = 0`, and `(U, H)` where `η ≠ 0`
      (`exists_injOn_angle`, `exists_injOn_UH`);
    - one return, from a limit point of the integer-time visits (`exists_return`);
    - open return sets (`isOpen_fix`);
    - the common period (`common_period_torus`) and a common class `k ≠ 0` (`orbit_class`).
  - `Theory/Fields/ExteriorFieldLines`:
    - `curve_unique`: integral curves of a `C¹` field on an open set are unique;
    - `reparam`: the change of time from `X` to `B`;
    - **`closed_field_lines`**: there are `A > 0` and `k ∈ ℤ² \ {0}` with `Φ_A p = p + k` for all
      `p`. Through each `F p` the `B`-line `δ` lies on the torus and returns exactly at the times
      `τ ℤ`, `τ > 0`. Every integral curve of `B` in `D` through `F p` equals `δ`. Its parameter
      lift `L` satisfies `L(u + τ) = L u + k`.
- **18 December 2026, item 5 in part** (default build, standard axioms only).
  `Theory/Fields/ExteriorWinding`:
  - `HasTransform L ι` (`|Q| → ∞` and `P/Q → ι`).
  - `hasTransform_iff_of_periodic`: a lift with `L(t + τ) = L t + (p, q)` has a transform iff
    `q ≠ 0`, and then it is `p/q`.
  - Regression tests:
    - `meridian_no_transform` together with `meridian_ratio_tendsto_zero` (Lean's `t/0 = 0`
      tends to `0`, so the `|Q| → ∞` clause is needed);
    - `longitude_transform`;
    - `hasTransform_shear` (shearing by `k` meridians shifts the transform by `k`, so the value
      depends on the basis).
  - `ClosedWinding D B F` packages the conclusion: `closedWinding_of_rotation`,
    `winding_of_rotation`.

  **Not formalized at this stage** (done in the entry "item 5 completed" below): that `k` is `±μ` (no transform) or `±λ` (transform `0`) in the preferred
  basis `μ = ker(H₁T → H₁V)`, `λ = ker(H₁T → H₁E)`, and that `V ⊂ D` forces `±λ`. This needs:
  - `H₁(V) ≅ ℤ` and `H₁(E) ≅ ℤ`, and the basis property by Mayer–Vietoris with collars, for an
    embedded solid torus;
  - primitivity of embedded essential curves on `T²`;
  - the innermost-orbit argument with the Jordan disc of the planar orbit;
  - a period map from `H₁` to integrals of closed forms.

  TauCeti supplies the general tools (Schoenflies, Mayer–Vietoris, `H₁` of `S¹ × S¹`, collars),
  but assembling them for an embedded solid torus is a large singular-homology development.
  Until it exists, the class is computed only in the given parametrization, where its two
  coordinates can both be nonzero.
- **18 December 2026, item 6** (`Theory/Fields/ExteriorTorusPaper`, on demand, standard axioms
  only):
  - `VacuumField.exterior_torus_classification` (Theorem 1.2's closure and winding, with the
    rotation from Theorem 1.1);
  - `VacuumField.rank_torus_closed` (the same from `R(B) = 0` on one open set, rotation from
    Theorem 2.2);
  - `VacuumField.rank_dense_of_never_closes`: Corollary 4.1 when one line on a magnetic torus
    never returns. Then `S = {x ∈ D | R(B) x ≠ 0}` is open and `D ⊆ closure S`. There is no
    quasisymmetry hypothesis, and `R` may vanish on `T`.

  The branch "closes with `p ≠ 0` and `q ≠ 0`" waits on the preferred basis (done below).
- **18 December 2026, item 5 completed: Theorem 1.2 and Corollary 4.1** (default build except the
  paper forms; standard axioms only). The torus is `T = Ψ(∂D̄ × ℝ/ℤ)` for a smoothly embedded solid
  torus `Ψ` (`SolidTorusMap`: `C²`, 1-periodic, injective on `D̄ × [0,1)`, immersion), with
  `torusParam Ψ (θ, φ) = Ψ(e^{2πiθ}, φ)`.
  - `ExteriorPrimitive.primitive_class`: the common lattice class `k` is primitive.
  - `ExteriorInnermost.exists_innermost`: a line of smallest maximal height closes into a Jordan
    curve in its plane through the axis, whose filled hull meets `T` only on the curve.
  - `ExteriorSolidTorus`: `Ψ` gives a TauCeti `IsSolidTorusNeighborhood` (open image by the
    inverse function theorem) whose exterior frontier is `T`.
  - `ExteriorTorusClass`: the class of a loop on `T` lifted with displacement `(k₁, k₂)` is
    `torusCurveClass (k₁, k₂)`; `ker (H₁T → H₁V) = span μ`; `ker (H₁T → H₁E) ≤ span λ`, with
    `λ = λ₀ − n μ` TauCeti's preferred longitude (`n` the framing number); `disc_cases`: the
    Jordan disc of the innermost line (by TauCeti's Schoenflies) lies in `V` or in `E`.
  - `ExteriorMeridian.primitive_add_int_meridian`: if `V ⊂ D`, the primitive `U` of `B♭` on the
    parameter plane is invariant under `(1, 0)`, since `B♭` is exact on a neighbourhood of each
    meridian disc. Since `U` grows at unit rate along the lines, a line of class `(±1, 0)` would
    have period 0.
  - **`MagneticTorus.torus_classification`**: integers `(k₁, k₂)` such that either
    `(k₁, k₂) = (±1, 0)`, the class is `±μ` and generates `ker (H₁T → H₁V)`, or
    `(k₁, k₂) = ±(−n, 1)`, the class is `±λ` and generates `ker (H₁T → H₁E)`; `V ⊂ D` forces
    `k₂ ≠ 0`; every line is closed with lift displacement `(k₁, k₂)` and loop class
    `torusCurveClass (k₁, k₂)`; no transform in the first case, transform `0` in the `(μ, λ)`
    coordinates in the second. Packaged as `TorusLinesClassified`.
  - `MagneticTorus.preferred_coord_eq_zero`: under a rotation symmetry, the once-around class of
    a closed line has a zero coordinate in the preferred basis.
  - Paper forms (`ExteriorTorusPaper`, on demand): `VacuumField.exterior_torus_lines_classified`
    (rotation from Theorem 1.1), `VacuumField.rank_torus_lines_classified` (from Theorem 2.2),
    `VacuumField.rank_dense_of_mixed_class` (Corollary 4.1, `p ≠ 0`, `q ≠ 0`).

  Reading choices: `T` is given as the boundary of a smoothly embedded solid torus, which is how
  the manuscript introduces `V`.
- **18 December 2026, statements aligned with the manuscript.**
  - `MagneticTorus.preferred_coord_eq_zero` and `VacuumField.rank_dense_of_mixed_class` now allow
    any return time `τ`, so the line may be traversed several times. The class is then
    `torusCurveClass (m k₁, m k₂)`, and TauCeti's `coord_shiftLongitude` gives its preferred
    coordinates `(m (k₁ + n k₂), m k₂)`.
  - `SolidTorusMap.magneticTorus`: the paper forms of Theorem 1.2 and Corollary 4.1 assume only
    what the manuscript does: `T = ∂V ⊆ D`, `B ≠ 0` on `T` and `B` tangent to `T`. Tangency means
    lying in the span of the two partial derivatives of the parametrization. The regularity,
    periodicity, injectivity and immersion of `torusParam Ψ` follow from `SolidTorusMap Ψ`.
  - Remaining difference in proof, not in statement: Theorem 1.1 is proved along the manuscript's
    §3 outline (Kelvin expansion `exterior_expansion`; cone identity `cross_u_w`,
    `leading_null_cone`; binary forms `fourteen`, `rootMultiplicity_eq`, `eq_zero_of_Nc`,
    `leading_axisymmetric`; re-centring `translate_mpole`). Its last step uses the pole test
    (`PoleJet.pole_zero_imp`) instead of Lemma 3.5 and the multiplicity count (orders) of the
    manuscript's last appendix, which are not formalized.
- **Hidden-assumption check** (as the brief asks):
  - No return time, orbit class, transform or global potential is assumed: the return comes from
    `exists_return`, the class from `orbit_class`, and `U`, `H` are constructed on the simply
    connected parameter plane.
  - The torus hypotheses are `C²`, periodic, injective mod `ℤ²`, an immersion, in `D`, tangent to
    `B` and with `B ≠ 0`. No flux label and no intersection with a QS region are assumed.
  - The only uniform constants are bounds of continuous periodic functions.
  - `HasTransform` requires `|Q| → ∞` explicitly.
  - The rotation enters only through `RotationSymmetry`, so the Theorem 1.1 and Theorem 2.2 routes
    stay separate.

