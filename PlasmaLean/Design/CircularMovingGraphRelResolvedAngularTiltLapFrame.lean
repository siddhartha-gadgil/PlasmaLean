/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMeridian
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # Tangent-frame identities on a sphere -/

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

namespace Lap
open Rel.Kernel

theorem axis_pair (p a b : Space) :
    ∑ i, rot i (linear a) p * rot i (linear b) p =
      ‖p‖^2 * ⟪a,b⟫ - ⟪p,a⟫ * ⟪p,b⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [linear_rot,PiLp.inner_apply,Fin.sum_univ_three]
  simp [axisVelocity]
  ring

theorem orthogonal (p a b : Space) (h : ⟪a,b⟫ = 0) :
    ∑ i, rot i (linear a) p * rot i (linear b) p = -⟪p,a⟫ * ⟪p,b⟫ := by
  rw [axis_pair,h]
  ring

theorem normal_sq (p b : Space) (h : ‖p‖*‖b‖ = 1) :
    ∑ i, (rot i (linear b) p)^2 = 1 - ⟪p,b⟫^2 := by
  simp_rw [sq]
  rw [axis_pair,real_inner_self_eq_norm_sq,← mul_pow,h,one_pow]

theorem zero (f : Space → ℝ) (i : Fin 3) (p : Space) : curve f i p 0 = f p := by
  unfold curve
  rw [Function.comp_apply, show AngleTest.orbit i p 0 = p by
      ext j; fin_cases i <;> fin_cases j <;> simp [AngleTest.orbit,Bath.turn]]

end Lap

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
