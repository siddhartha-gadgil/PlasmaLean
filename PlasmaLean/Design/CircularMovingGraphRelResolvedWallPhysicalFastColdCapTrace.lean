/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapTwenty

/-! # Pressure jump, trace shear and the exact sheet norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

open Onset.Sensor Contract Burn Cuts Mild.Pulse.Spatial
variable {X Y : Space}
/-- Chord length between the two unit directions. The expression is
still defined at a zero field, where its weight in the identity vanishes. -/
def shear (X Y : Space) := ‖‖X‖⁻¹ • X - ‖Y‖⁻¹ • Y‖

theorem shear_id (X Y : Space) :
    ‖X-Y‖^2 = (‖Y‖-‖X‖)^2 + ‖X‖ * ‖Y‖ * (shear X Y)^2 := by
  by_cases h : X = 0
  · simp [h]
  by_cases k : Y = 0
  · simp [k]
  have a := norm_pos_iff.mpr h
  have d := norm_pos_iff.mpr k
  rw [shear,norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr a).le,Real.norm_of_nonneg (inv_pos.mpr d).le,
    real_inner_smul_left,real_inner_smul_right]
  field_simp
  ring

theorem weight_eq (u : Traces v) (h : p ∈ frontier (outsideRegion v)) :
    ‖u.weight p‖ = ‖v.v.G p - Onset.Sensor.exterior v p‖ := by
  obtain ⟨J⟩ := gaps u
  have a := J.last_trace h
  rw [u.last.front] at h
  obtain ⟨q,rfl⟩ := h
  rw [jump_sq] at a
  rw [sheet_value]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a

theorem drop (u : Traces v) (h : p ∈ frontier (outsideRegion v)) :
    ‖Onset.Sensor.exterior v p‖^2-‖v.v.G p‖^2 = 57.6 := by
  have d := (Mollifier.Residual.last u h).drop
  exact d.trans (by norm_num)

/-- Exact scalar test for the outer jump, including the shear.
The first term is forced by pressure balance alone. -/
theorem jump_id (u : Traces v) (h : p ∈ frontier (outsideRegion v)) :
    let X := v.v.G p
    let Y := Onset.Sensor.exterior v p
    ‖u.weight p‖^2 = (57.6 / (‖Y‖+‖X‖))^2 + ‖X‖ * ‖Y‖ * (shear X Y)^2 := by
  intro X Y
  have a : ‖Y‖^2-‖X‖^2 = 57.6 := drop u h
  have b : 0 < ‖Y‖ + ‖X‖ := by nlinarith only [a,norm_nonneg X,norm_nonneg Y]
  rw [weight_eq u h,shear_id]
  rw [show 57.6 / (‖Y‖+‖X‖) = ‖Y‖-‖X‖ from
    (div_eq_iff b.ne').mpr (by linarith only [a])]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
