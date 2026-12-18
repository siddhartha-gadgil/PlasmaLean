/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorRigidityFull

/-!
# Theorems 1.1 and 2.2 of the exterior-rigidity manuscript, as stated (N-221)

The manuscript (Gadgil–Pingali, illustrated version) states the exterior theorem with a *unit*
axis, and the rank theorem with a weakly quasisymmetric ball inside **every** nonempty open subset
of the region. The compiled theorems give `a ≠ 0`, and a ball inside the open set where the rank
form is assumed to vanish. This module assembles the statements as printed.

* `VacuumField.exterior_rigidity_unit` — Theorem 1.1 (`rigid`), with `‖a‖ = 1`.
* `VacuumField.rankForm_eq_zero_of_open` — vanishing of `R(B)` on one nonempty open set continues
  to the connected region (the continuation step of Proposition 2.1, without quasisymmetry).
* `VacuumField.rank_rigidity_unit` — the first part of Theorem 2.2 (`rankrig`), unit axis.
* `VacuumField.rank_theorem` — Theorem 2.2 in full: if `R(B) = 0` on a nonempty open subset, then
  the rotation exists, and every nonempty open `W ⊆ D` contains a ball on which `B` is weakly
  quasisymmetric with a `C²` flux and generator `K`.

On-demand module (imports `ExteriorRigidityFull`).
-/

@[expose] public section

namespace PlasmaLean.Fields.ExteriorPaper

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank PlasmaLean.Contract
open scoped RealInnerProductSpace Gradient Topology

theorem cross_smul_left' (t : ℝ) (u v : Space) : cross (t • u) v = t • cross u v := by
  ext i
  fin_cases i <;> simp [cross, crossProduct]

theorem differentiableAt_rot (a c x : Space) :
    DifferentiableAt ℝ (fun y => cross a (y - c)) x := by
  have h : (fun y => cross a (y - c)) = fun y => PoleJet.crossCLM a (y - c) := by
    funext y; rw [PoleJet.crossCLM_apply]
  rw [h]
  exact (PoleJet.crossCLM a).differentiableAt.comp x (differentiableAt_id.sub_const c)

/-- **Normalising the axis.** Both rotation identities are linear in `a`, so a rotation
symmetry with `a ≠ 0` gives one with a unit vector. -/
theorem unit_of_ne {D : Set Space} {B : Space → Space} {c a : Space}
    (h : ∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧
      ⟪cross a (x - c), B x⟫ = 0) :
    ∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross (‖a‖⁻¹ • a) (y - c)) B x = 0 ∧
      ⟪cross (‖a‖⁻¹ • a) (x - c), B x⟫ = 0 := by
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  have e : (fun y => cross (‖a‖⁻¹ • a) (y - c)) = fun y => ‖a‖⁻¹ • cross a (y - c) := by
    funext y; exact cross_smul_left' _ _ _
  have e' : (fun y => ‖a‖⁻¹ • cross a (y - c)) = ‖a‖⁻¹ • fun y => cross a (y - c) := rfl
  refine ⟨?_, ?_⟩
  · rw [e, e', VectorField.lieBracket_const_smul_left (differentiableAt_rot a c x), h1, smul_zero]
  · rw [cross_smul_left', inner_smul_left, h2, mul_zero]

theorem norm_unit {a : Space} (ha : a ≠ 0) : ‖‖a‖⁻¹ • a‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]

/-- **Theorem 1.1 (`rigid`), with a unit axis.** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_rigidity_unit {D U : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∃ x ∈ D, B x ≠ 0) (hUD : U ⊆ D) (hU : IsOpen U)
    {x₀ : Space} (hx₀ : x₀ ∈ U) (h : WeakQS B ξ ψ U) (hψ : ∀ x ∈ U, ContDiffAt ℝ 2 ψ x) :
    ∃ c a : Space, ‖a‖ = 1 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧
        ⟪cross a (x - c), B x⟫ = 0 := by
  obtain ⟨c, a, ha, hrot⟩ :=
    hB.exterior_rigidity_of_exists_ne hD hR hext hdec hne hUD hU hx₀ h hψ
  exact ⟨c, ‖a‖⁻¹ • a, norm_unit ha, unit_of_ne hrot⟩

/-- **Continuation of the rank identity from one open set.** If `R(B)` vanishes on a nonempty
open subset of a connected vacuum region, it vanishes on the whole region. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rankForm_eq_zero_of_open {D U : Set Space}
    {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D) (hU : IsOpen U)
    (hUD : U ⊆ D) {x₀ : Space} (hx₀ : x₀ ∈ U) (hU0 : ∀ x ∈ U, rankForm B x = 0) :
    ∀ x ∈ D, rankForm B x = 0 := by
  have hA := hB.analyticOnNhd
  have hzero : rankForm B =ᶠ[𝓝 x₀] 0 :=
    Filter.mem_of_superset (hU.mem_nhds hx₀) fun y hy => hU0 y hy
  exact fun x hx => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (analyticOnNhd_rankForm hA) hD (hUD hx₀) hzero hx

/-- **Theorem 2.2 (`rankrig`), first part, with a unit axis.** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_rigidity_unit {D U : Set Space}
    {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∃ x ∈ D, B x ≠ 0) (hU : IsOpen U) (hUD : U ⊆ D)
    {x₀ : Space} (hx₀ : x₀ ∈ U) (hU0 : ∀ x ∈ U, rankForm B x = 0) :
    ∃ c a : Space, ‖a‖ = 1 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧
        ⟪cross a (x - c), B x⟫ = 0 := by
  obtain ⟨c, a, ha, hrot⟩ := hB.rank_rigidity hD hR hext hdec
    ((hB.exists_far_ne_iff hD hext).2 hne) hU hUD hx₀ hU0
  exact ⟨c, ‖a‖⁻¹ • a, norm_unit ha, unit_of_ne hrot⟩

/-- **Theorem 2.2 (`rankrig`) as stated.** For an exterior vacuum field with `B ≢ 0`, if `R(B)`
vanishes on a nonempty open subset of `D`, then `B` has a rotation symmetry with `K · B = 0` about
a unit axis, and **every** nonempty open `W ⊆ D` contains a ball on which `B` is weakly
quasisymmetric, with a `C²` flux and a rotation generator `y ↦ a' × (y − c')`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_theorem {D U : Set Space}
    {B : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∃ x ∈ D, B x ≠ 0) (hU : IsOpen U) (hUD : U ⊆ D)
    {x₀ : Space} (hx₀ : x₀ ∈ U) (hU0 : ∀ x ∈ U, rankForm B x = 0) :
    (∃ c a : Space, ‖a‖ = 1 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧
        ⟪cross a (x - c), B x⟫ = 0) ∧
    ∀ W : Set Space, IsOpen W → W ⊆ D → W.Nonempty →
      ∃ c a : Space, a ≠ 0 ∧ ∃ x r, 0 < r ∧ Metric.ball x r ⊆ W ∧ ∃ ψ : Space → ℝ,
        ContDiffOn ℝ 2 ψ (Metric.ball x r) ∧
        WeakQS B (fun y => cross a (y - c)) ψ (Metric.ball x r) := by
  refine ⟨hB.rank_rigidity_unit hD hR hext hdec hne hU hUD hx₀ hU0, ?_⟩
  rintro W hW hWD ⟨w, hw⟩
  have hall := hB.rankForm_eq_zero_of_open hD hU hUD hx₀ hU0
  exact hB.exists_ball_weakQS_of_rank hD hR hext hdec ((hB.exists_far_ne_iff hD hext).2 hne)
    hW hWD hw fun x hx => hall x (hWD hx)

end PlasmaLean.Fields.ExteriorPaper
