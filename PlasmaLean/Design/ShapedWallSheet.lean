/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.EmbeddedSurfaces
public import PlasmaLean.Theory.Fields.CylAlgebra

/-!
# Dimensional pressure tuning on a fixed magnetic geometry

A common positive multiplier on two one-sided vacuum fields preserves the
geometry of their field lines and scales the magnetic-pressure jump by its
square. The C1 statement is for an actual one-sided smooth field. The two
different interface traces are never glued into a globally continuous field.
-/

public section
noncomputable section

namespace PlasmaLean.Design.ShapedWallSheet

open PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Vacuum
open scoped InnerProductSpace

/-- Constant multiplication scales the actual Ampère integral along the
contract's fixed poloidal loop, with its original orientation and permeability. -/
theorem loopCurrent_smul (c μ : ℝ) (B : Space → Space) (R z : ℝ → ℝ → ℝ) (φ : ℝ) :
    loopCurrent μ (c • B) R z φ = c * loopCurrent μ B R z φ := by
  simp only [loopCurrent, poloidalCirculation, lineIntegral, Pi.smul_apply,
    real_inner_smul_left, intervalIntegral.integral_const_mul]
  ring

/-- The same parametrized surface and rotation satisfy the field-torus
equation. Its tangent coefficient is divided by the field multiplier. -/
theorem fieldTorus_smul {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι c : ℝ}
    (hc : 0 < c) (h : FieldTorus B R z ι) : FieldTorus (c • B) R z ι := by
  refine { h with flow := ?_ }
  intro θ φ
  obtain ⟨k, hk⟩ := h.flow θ φ
  refine ⟨k / c, ?_⟩
  simpa [Pi.smul_apply, smul_smul, div_mul_cancel₀ _ hc.ne'] using hk

/-- The oriented unit direction is unchanged pointwise under positive
scaling, including the conventional zero normalized vector at a field null. -/
theorem unit_direction_smul (v : Space) {c : ℝ} (hc : 0 < c) :
    ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, hc.ne']

/-- Positive scaling preserves the project's embedded C1 predicate at
zero current allowance on the identical family with identical windings. -/
theorem embeddedCurrentFreeTransform_smul_zero {μ ιmin c : ℝ} {B : Space → Space}
    {S : Set SurfaceData} (hc : 0 < c) (h : EmbeddedCurrentFreeTransform μ B S 0 ιmin) :
    EmbeddedCurrentFreeTransform μ (c • B) S 0 ιmin := by
  refine { h with torus := ?_, field_continuous := ?_, current_le := ?_ }
  · intro s hs
    obtain ⟨hT, hAng⟩ := h.torus s hs
    exact ⟨fieldTorus_smul hc hT, hAng⟩
  · intro s hs θ
    exact (h.field_continuous s hs θ).const_smul c
  · intro s hs
    have hzero : s.current μ B = 0 := abs_nonpos_iff.mp (h.current_le s hs)
    simpa [SurfaceData.current, loopCurrent_smul, SurfaceData.current.eq_def] using
      (show |c * s.current μ B| ≤ 0 by simp [hzero])

/-- The local vacuum equations, the two separate tangent traces, the
vacuum-side meridional circulation, and scalar normal force balance.
The regions, interface, unit normal, and actual meridian are supplied by
the geometry. The inner pressure is constant and the outer pressure is zero. -/
structure VacuumSheet (μ : ℝ) (Ωin Ωout Γ : Set Space) (n : Space → Space)
    (edge : SurfaceData) (inner outer : Space → Space) (pressure : ℝ) : Prop where
  mu_pos : 0 < μ
  inner_vacuum : VacuumField Ωin inner
  outer_vacuum : VacuumField Ωout outer
  interface_frontier : Γ ⊆ frontier Ωin ∩ frontier Ωout
  inner_trace : ∀ x ∈ Γ, ContinuousWithinAt inner (closure Ωin) x
  outer_trace : ∀ x ∈ Γ, ContinuousWithinAt outer (closure Ωout) x
  normal_unit : ∀ x ∈ Γ, ‖n x‖ = 1
  meridian_on_sheet : ∀ θ, edge.loop θ ∈ Γ
  inner_tangent : ∀ x ∈ Γ, ⟪inner x, n x⟫_ℝ = 0
  outer_tangent : ∀ x ∈ Γ, ⟪outer x, n x⟫_ℝ = 0
  zero_current : edge.current μ outer = 0
  strength_jump : ∀ x ∈ Γ, ‖outer x‖ ^ 2 - ‖inner x‖ ^ 2 = 2 * μ * pressure

/-- A common field multiplier scales pressure quadratically on the same
interface, retains vacuum on both original sides and preserves zero current. -/
theorem VacuumSheet.smul {μ p : ℝ} {Ωin Ωout Γ : Set Space} {n inner outer : Space → Space}
    {edge : SurfaceData} (h : VacuumSheet μ Ωin Ωout Γ n edge inner outer p) (c : ℝ) :
    VacuumSheet μ Ωin Ωout Γ n edge (c • inner) (c • outer) (c ^ 2 * p) := by
  refine ⟨h.mu_pos, h.inner_vacuum.smul c, h.outer_vacuum.smul c, h.interface_frontier,
    fun x hx => (h.inner_trace x hx).const_smul c,
    fun x hx => (h.outer_trace x hx).const_smul c, h.normal_unit, h.meridian_on_sheet,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [Pi.smul_apply, real_inner_smul_left, h.inner_tangent x hx]
  · intro x hx
    simp [Pi.smul_apply, real_inner_smul_left, h.outer_tangent x hx]
  · change loopCurrent μ (c • outer) edge.R edge.z edge.φ₀ = 0
    rw [loopCurrent_smul, show loopCurrent μ outer edge.R edge.z edge.φ₀ = 0 from h.zero_current,
      mul_zero]
  · intro x hx
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination c ^ 2 * h.strength_jump x hx

/-- The positive scale sending the seed dimensional pressure to its target. -/
def pressureScale (p target : ℝ) : ℝ := Real.sqrt (target / p)

/-- The square-root ratio is positive and gives exactly the target pressure. -/
theorem pressureScale_spec {p target : ℝ} (hp : 0 < p) (ht : 0 < target) :
    0 < pressureScale p target ∧ (pressureScale p target) ^ 2 * p = target := by
  exact ⟨Real.sqrt_pos.2 (div_pos ht hp), by
    rw [pressureScale, Real.sq_sqrt (div_pos ht hp).le, div_mul_cancel₀ _ hp.ne']⟩

/-- At a fixed reference location, scaling its positive field strength with
the pressure leaves the dimensionless beta exactly unchanged. -/
theorem reference_beta_preserved {μ p target B : ℝ} (hp : 0 < p) (ht : 0 < target)
    (hB : 0 < B) :
    2 * μ * target / (pressureScale p target * B) ^ 2 = 2 * μ * p / B ^ 2 := by
  obtain ⟨hc, hscale⟩ := pressureScale_spec hp ht
  field_simp [hc.ne', hB.ne']
  linear_combination μ * hscale.symm

/-- A prescribed positive dimensional target is attained with the exact
local sheet and the original zero-current embedded C1 surface family on the
retained smooth core continuation. -/
theorem attain_dimensional_pressure {μ p target ιmin : ℝ} {Ωin Ωout Γ : Set Space}
    {n inner outer : Space → Space} {edge : SurfaceData} {S : Set SurfaceData}
    (hp : 0 < p) (ht : 0 < target) (sheet : VacuumSheet μ Ωin Ωout Γ n edge inner outer p)
    (core : EmbeddedCurrentFreeTransform μ inner S 0 ιmin) :
    VacuumSheet μ Ωin Ωout Γ n edge (pressureScale p target • inner)
        (pressureScale p target • outer) target ∧
      EmbeddedCurrentFreeTransform μ (pressureScale p target • inner) S 0 ιmin := by
  obtain ⟨hc, hscale⟩ := pressureScale_spec hp ht
  have scaled := sheet.smul (pressureScale p target)
  rw [hscale] at scaled
  exact ⟨scaled, embeddedCurrentFreeTransform_smul_zero hc core⟩

/-- Holding a nonzero reference strength fixed removes the scaling freedom. -/
theorem fixed_reference_forces_same_pressure {p target B : ℝ} (hp : 0 < p)
    (ht : 0 < target) (hB : 0 < B) (hfixed : pressureScale p target * B = B) :
    target = p := by
  have hc : pressureScale p target = 1 := (mul_eq_right₀ hB.ne').mp hfixed
  simpa [hc] using (pressureScale_spec hp ht).2.symm

/-- Four times the pressure requires twice the field amplitude. -/
theorem pressureScale_quadruple {p : ℝ} (hp : 0 < p) : pressureScale p (4 * p) = 2 := by
  rw [pressureScale, mul_div_cancel_right₀ _ hp.ne']
  exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 2)).2 (by norm_num)

end PlasmaLean.Design.ShapedWallSheet
