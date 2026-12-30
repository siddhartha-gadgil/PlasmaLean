/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapProduct

/-! # The meridian identity on a single momentum sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open AngleTest Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

/-- The multiplier need only agree on the sphere in question. Neither its
extension in the radial direction nor its values at the origin enter. -/
theorem lap_eq (p w l : Space) (m c d : ℝ) (f : ℝ → ℝ) (F : Space → ℝ)
    (a : p ≠ 0) (j : ‖w‖ = 1) (o : ⟪w,l⟫ = 0)
    (g : ContDiffAt ℝ 2 f (-⟪p,w⟫/‖p‖))
    (h : ∀ u, ‖u‖ = ‖p‖ → F u = c + d*⟪V m u,l⟫ * f (-⟪u,w⟫/‖u‖)) :
    AngleTest.lap F p = d*⟪V m p,l⟫ * meridian 0 f (-⟪p,w⟫/‖p‖) := by
  let A := (Collision.H m p)⁻¹ • l
  let Z := (-‖p‖⁻¹) • w
  have z (u : Space) : ⟪u,Z⟫ = -⟪u,w⟫/‖p‖ := by
    rw [show Z = (-‖p‖⁻¹) • w from rfl,real_inner_smul_right]
    ring
  have e (u : Space) (r : ‖u‖ = ‖p‖) : ⟪u,A⟫ = ⟪V m u,l⟫ := by
    unfold A V Collision.H
    rw [real_inner_smul_right,real_inner_smul_left,r]
  have n : 0 < ‖p‖ := norm_pos_iff.mpr a
  have b : ‖p‖ * ‖Z‖ = 1 := by
    rw [show Z = (-‖p‖⁻¹) • w from rfl,norm_smul,norm_neg,Real.norm_of_nonneg
      (by positivity),j,mul_one,mul_inv_cancel₀ n.ne']
  have i : ⟪A,Z⟫ = 0 := by
    unfold A Z
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm w,o,mul_zero,mul_zero]
  rw [← e p rfl,← z p]
  apply Lap.transverse p A Z c d f F i b
  · rw [z]; exact g
  intro u r
  rw [h u r,z u,e u r,r]

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
