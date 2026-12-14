/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleJetCore
public import PlasmaLean.Theory.Fields.ExteriorRigidity
public import PlasmaLean.Theory.Fields.ExteriorTorus
public import PlasmaLean.Theory.Fields.ExteriorLine
public import PlasmaLean.Theory.Fields.QSParallel
public import PlasmaLean.Theory.Fields.QSWall
public import PlasmaLean.Theory.Fields.QSWallSard
public import PlasmaLean.Theory.Fields.RankConverse
public import PlasmaLean.Theory.Fields.ModesLemma

/-!
# The exterior rigidity theorem (note §10–16; paper, Theorem [rigid]), unconditional

Discharges the hypothesis `PoleTest` of `VacuumField.exterior_rigidity_of_poleTest` with the
certified pole test `pole_eq_zero`.

On-demand module (its import `PoleJetCore` is a heavy certificate kept out of the default
build); checked by `scripts/check_axioms_heavy.lean`. Completes Q-40 (N-219).
-/

@[expose] public section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank PlasmaLean.Contract
open scoped RealInnerProductSpace Gradient

/-- **The pole test holds**, by the certificate `pole_eq_zero`. -/
theorem poleTest : PoleTest := fun _ _ _ hL hj hk h0 h1 => pole_eq_zero hL hj hk h0 h1

/-- **The exterior rigidity theorem (note §10–16; paper, Theorem [rigid]).** A vacuum field on a
connected region containing the exterior of a ball, decaying as `O(‖x‖⁻³)`, not eventually
zero, and weakly quasisymmetric on a nonempty open subset, is rotationally symmetric about a
line: `[K, B] = 0` and `K · B = 0` on the whole region for `K y = a × (y − c)` with `a ≠ 0`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_rigidity {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ c a : Space, a ≠ 0 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧ ⟪cross a (x - c), B x⟫ = 0 :=
  hB.exterior_rigidity_of_poleTest poleTest hD hR hext hdec hne hTD hT hx₀ h hψ

/-- **The exterior rigidity theorem, rank form.** As `exterior_rigidity`, with the rank identity
`R(B) = 0` on `D` as hypothesis in place of weak quasisymmetry. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_rigidity_of_rank {D : Set Space}
    {B : Space → Space} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hrank : ∀ x ∈ D, rankForm B x = 0) :
    ∃ c a : Space, a ≠ 0 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧ ⟪cross a (x - c), B x⟫ = 0 :=
  hB.exterior_rigidity_of_rank_of_poleTest poleTest hD hR hext hdec hne hrank

/-- **Rank rigidity.** If `R(B)` vanishes on a nonempty open subset `U` of `D`, then
`[K, B] = 0` and `K · B = 0` on `D` for a rotation field `K y = a × (y − c)`, `a ≠ 0`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_rigidity {D U : Set Space}
    {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hU : IsOpen U) (hUD : U ⊆ D)
    {x₀ : Space} (hx₀ : x₀ ∈ U) (hU0 : ∀ x ∈ U, rankForm B x = 0) :
    ∃ c a : Space, a ≠ 0 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧ ⟪cross a (x - c), B x⟫ = 0 :=
  hB.rank_rigidity_of_poleTest poleTest hD hR hext hdec hne hU hUD hx₀ hU0

/-- **No rotational transform (paper, Theorem [twist]).** An exterior vacuum field (connected `D`
containing the exterior of a ball, `O(‖x‖⁻³)` decay) that is weakly quasisymmetric on a nonempty
open subset of `D` has `ι = 0` on every field torus (about the `z`-axis) **lying in `D`**. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_iota_zero {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x)
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hι : IotaOnTorus B R z ι)
    (hFD : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) ∈ D) : ι = 0 :=
  hB.exterior_iota_zero_of_poleTest poleTest hD hR hext hdec hTD hT hx₀ h hψ hι hFD

/-- **No rotational transform, rank form**: as `exterior_iota_zero`, with `R(B) = 0` on `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_iota_zero_of_rank {D : Set Space}
    {B : Space → Space} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hrank : ∀ x ∈ D, rankForm B x = 0) {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (hι : IotaOnTorus B R z ι) (hFD : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) ∈ D) : ι = 0 :=
  hB.exterior_iota_zero_of_rank_of_poleTest poleTest hD hR hext hdec hrank hι hFD

/-- **Density of the obstruction (paper, Corollary [dense]).** If an exterior vacuum field has a
field torus in `D` with `ι ≠ 0`, the set `{x ∈ D | R(B)(x) ≠ 0}` is open and dense in `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_dense {D : Set Space} {B : Space → Space}
    (hB : VacuumField D B) (hD : IsPreconnected D)
    {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hT : IotaOnTorus B R z ι)
    (hFD : ∀ θ φ, cylPoint (R θ φ) φ (z θ φ) ∈ D) (hι : ι ≠ 0) :
    IsOpen {x | x ∈ D ∧ rankForm B x ≠ 0} ∧ D ⊆ closure {x | x ∈ D ∧ rankForm B x ≠ 0} :=
  hB.rank_dense_of_poleTest poleTest hD hR hext hdec hT hFD hι

/-- **The exterior rigidity theorem with `B ≢ 0`** (paper, Theorem [rigid] as stated): as
`exterior_rigidity`, with the hypothesis that `B` is nonzero somewhere in `D` in place of nonzero
at points of arbitrarily large norm (equivalent by `VacuumField.exists_far_ne_iff`). -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_rigidity_of_exists_ne {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∃ x ∈ D, B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ c a : Space, a ≠ 0 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧ ⟪cross a (x - c), B x⟫ = 0 :=
  hB.exterior_rigidity hD hR hext hdec ((hB.exists_far_ne_iff hD hext).2 hne) hTD hT hx₀ h hψ

/-- **No rotational transform about any line (paper, Theorem [twist], general line).** As
`exterior_iota_zero`, for a field torus about the line `{d + t ρ e_z}` (`IotaOnTorusAbout`, with
`ρ` an orientation-preserving rotation) lying in `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_iota_zero_about {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x)
    {ρ : Space ≃ₗᵢ[ℝ] Space} (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b)) {d : Space}
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hι : IotaOnTorusAbout ρ d B R z ι)
    (hFD : ∀ θ φ, ρ (cylPoint (R θ φ) φ (z θ φ)) + d ∈ D) : ι = 0 :=
  hB.exterior_iota_zero_about_of_poleTest poleTest hD hR hext hdec hTD hT hx₀ h hψ hρ hι hFD

/-- **No rotational transform about any line, rank form.** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_iota_zero_about_of_rank {D : Set Space}
    {B : Space → Space} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hrank : ∀ x ∈ D, rankForm B x = 0)
    {ρ : Space ≃ₗᵢ[ℝ] Space} (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b)) {d : Space}
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hι : IotaOnTorusAbout ρ d B R z ι)
    (hFD : ∀ θ φ, ρ (cylPoint (R θ φ) φ (z θ φ)) + d ∈ D) : ι = 0 :=
  hB.exterior_iota_zero_about_of_rank_of_poleTest poleTest hD hR hext hdec hrank hρ hι hFD

/-- **Density of the obstruction, any line (paper, Corollary [dense], general line).** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_dense_about {D : Set Space}
    {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    {R₁ C : ℝ} (hR : 0 < R₁) (hext : {x : Space | R₁ < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R₁ < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    {ρ : Space ≃ₗᵢ[ℝ] Space} (hρ : ∀ a b, ρ (cross a b) = cross (ρ a) (ρ b)) {d : Space}
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (hT : IotaOnTorusAbout ρ d B R z ι)
    (hFD : ∀ θ φ, ρ (cylPoint (R θ φ) φ (z θ φ)) + d ∈ D) (hι : ι ≠ 0) :
    IsOpen {x | x ∈ D ∧ rankForm B x ≠ 0} ∧ D ⊆ closure {x | x ∈ D ∧ rankForm B x ≠ 0} :=
  hB.rank_dense_about_of_poleTest poleTest hD hR hext hdec hρ hT hFD hι

/-- **Weak generators are parallel to the rotation field (paper, Proposition [parallel]).** Under
the hypotheses of `exterior_rigidity`, with `K y = a × (y − c)` the rotation field it provides,
every weak generator satisfies `ξ × K = 0` on `T`, and `∇ψ ≠ 0` wherever `B ≠ 0` and `K ≠ 0`
(off the axis). -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.weakQS_parallel {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ c a : Space, a ≠ 0 ∧
      (∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧
        ⟪cross a (x - c), B x⟫ = 0) ∧
      (∀ x ∈ T, cross (ξ x) (cross a (x - c)) = 0) ∧
      ∀ x ∈ T, B x ≠ 0 → cross a (x - c) ≠ 0 → ∇ ψ x ≠ 0 :=
  hB.weakQS_parallel_of_poleTest poleTest hD hR hext hdec hne hTD hT hx₀ h hψ

/-- **No weakly quasisymmetric wall (paper, Corollary [wall]).** For a vacuum field `B` on a
connected exterior domain `D` with the decay of `exterior_rigidity`, and a bounded open
`Ω ⊆ D` with connected complement, there is no weak quasisymmetry `(ξ, ψ)` on `Ω` (`ξ ∈ C¹`,
`ψ ∈ C²`) for which the connected component through `x₀` of the level set
`{x ∈ Ω | ψ x = ψ x₀}` is compact and free of critical points of `ψ`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.not_wall
    {D Ω : Set Space} {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ωᶜ) (hΩD : Ω ⊆ D)
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (hdiv : ∀ x ∈ Ω, divergence (fderiv ℝ ξ x) = 0)
    (hcross : ∀ x ∈ Ω, cross (B x) (ξ x) = -gradient ψ x)
    (hqs : ∀ x ∈ Ω, qsError B ξ x = 0) {x₀ : Space} (hx₀ : x₀ ∈ Ω)
    (hS : IsCompact (connectedComponentIn {x | x ∈ Ω ∧ ψ x = ψ x₀} x₀))
    (hgrad : ∀ x ∈ connectedComponentIn {x | x ∈ Ω ∧ ψ x = ψ x₀} x₀, gradient ψ x ≠ 0) :
    False :=
  hB.not_wall_of_poleTest poleTest hD hR hext hdec hΩ hΩb hΩc hΩD hξ hψ hdiv hcross hqs hx₀ hS
    hgrad

/-- **No weak quasisymmetry with a flux constant on the boundary** (paper, the consequence of
Corollary [wall] obtained from Sard's theorem). Under the hypotheses of `VacuumField.not_wall`,
if `ψ` is `C³` on `Ω`, continuous on `closure Ω` and equal to `c₀` on `frontier Ω`, then
`ψ = c₀` on `Ω`: there is no such solution with `ψ` nonconstant. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.eq_of_wall_boundary
    {D Ω : Set Space} {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ωᶜ) (hΩD : Ω ⊆ D)
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hψ : ContDiffOn ℝ 3 ψ Ω)
    (hdiv : ∀ x ∈ Ω, divergence (fderiv ℝ ξ x) = 0)
    (hcross : ∀ x ∈ Ω, cross (B x) (ξ x) = -gradient ψ x)
    (hqs : ∀ x ∈ Ω, qsError B ξ x = 0) {c₀ : ℝ} (hcont : ContinuousOn ψ (closure Ω))
    (hbd : ∀ y ∈ frontier Ω, ψ y = c₀) :
    ∀ x ∈ Ω, ψ x = c₀ :=
  hB.eq_of_wall_boundary_of_poleTest poleTest hD hR hext hdec hΩ hΩb hΩc hΩD hξ hψ hdiv hcross
    hqs hcont hbd

/-- **The converse to Prop [rankzero]** (paper, after Theorem [rankrig]): if the rank form
vanishes on a nonempty open `U` (for a field as in the exterior rigidity theorem), then some
small ball in `U` carries a local flux `ψ` with `K` as weak generator, `K y = a × (y − c)`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exists_ball_weakQS_of_rank {D U : Set Space}
    {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hU : IsOpen U) (hUD : U ⊆ D)
    {x₀ : Space} (hx₀ : x₀ ∈ U) (hU0 : ∀ x ∈ U, rankForm B x = 0) :
    ∃ c a : Space, a ≠ 0 ∧ ∃ x r, 0 < r ∧ Metric.ball x r ⊆ U ∧ ∃ ψ : Space → ℝ,
      ContDiffOn ℝ 2 ψ (Metric.ball x r) ∧
      WeakQS B (fun y => cross a (y - c)) ψ (Metric.ball x r) :=
  hB.exists_ball_weakQS_of_rank_of_poleTest poleTest hD hR hext hdec hne hU hUD hx₀ hU0

/-- **Lemma [modes] (paper, §"The linearised equation")**: for `Ψ` axisymmetric harmonic of
degree `ℓ ≥ 1`, `η` harmonic of degree `ℓ + j`, `j ≥ 1`, with azimuthal mode `k ≥ 1`, if
`d/dτ|_{τ=0} R(∇(r^{−2ℓ−1} Ψ + τ r^{−2ℓ−2j−1} η)) = 0` on `ℝ³ ∖ {0}` (complex-bilinear rank
form), then `j = k = 1`. -/
theorem _root_.PlasmaLean.Fields.Modes.modes {L j k : ℕ} (hL : 1 ≤ L) (hj : 1 ≤ j)
    (hk : 1 ≤ k) {Ψ η : CP} (hH : Ψ.IsHomogeneous L) (rH : rotOp Ψ = 0)
    (lH : MvPolynomial.laplacian Ψ = 0) (nH : Ψ ≠ 0) (hh : η.IsHomogeneous (L + j))
    (rh : rotOp η = MvPolynomial.C (Complex.I * k) * η) (lh : MvPolynomial.laplacian η = 0)
    (nh : η ≠ 0) (hrank : ∀ x : Space, x ≠ 0 →
      deriv (fun τ : ℝ => Modes.crank (Modes.fieldTau L j Ψ η τ) x) 0 = 0) :
    j = 1 ∧ k = 1 :=
  Modes.modes_of_poleTest poleTest hL hj hk hH rH lH nH hh rh lh nh hrank

/-- **Lemma [modes] for any nonzero `k ∈ ℤ`**: `j = 1` and `k = ±1`. -/
theorem _root_.PlasmaLean.Fields.Modes.modes_int {L j : ℕ} {k : ℤ} (hL : 1 ≤ L) (hj : 1 ≤ j)
    (hk : k ≠ 0) {Ψ η : CP} (hH : Ψ.IsHomogeneous L) (rH : rotOp Ψ = 0)
    (lH : MvPolynomial.laplacian Ψ = 0) (nH : Ψ ≠ 0) (hh : η.IsHomogeneous (L + j))
    (rh : rotOp η = MvPolynomial.C (Complex.I * k) * η) (lh : MvPolynomial.laplacian η = 0)
    (nh : η ≠ 0) (hrank : ∀ x : Space, x ≠ 0 →
      deriv (fun τ : ℝ => Modes.crank (Modes.fieldTau L j Ψ η τ) x) 0 = 0) :
    j = 1 ∧ (k = 1 ∨ k = -1) :=
  Modes.modes_int_of_poleTest poleTest hL hj hk hH rH lH nH hh rh lh nh hrank

end PlasmaLean.Fields.PoleJet
