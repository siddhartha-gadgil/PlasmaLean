/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneTest

/-! # Divergence rules for plane tests and weighted rows -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}

namespace Plane
open Asymptotics

variable {κ : Space → ℝ} {A : Space → Space} {H : ℝ → ℝ} {C η δ : ℝ}

variable {P Q j : Space → Space} {D a : ℝ} {h g : ℝ → ℝ}


theorem div_sum (p : DifferentiableAt ℝ P x) (q : DifferentiableAt ℝ Q x) :
    fieldDiv (fun y => P y + Q y) x = fieldDiv P x + fieldDiv Q x := by
  unfold fieldDiv
  erw [(p.hasFDerivAt.add q.hasFDerivAt).fderiv]
  simp [divOp_apply]
  ring

theorem div_diff (p : DifferentiableAt ℝ P x) (q : DifferentiableAt ℝ Q x) :
    fieldDiv (fun y => P y - Q y) x = fieldDiv P x - fieldDiv Q x := by
  unfold fieldDiv
  erw [(p.hasFDerivAt.sub q.hasFDerivAt).fderiv]
  simp [divOp_apply]
  ring

theorem div_weight (k : DifferentiableAt ℝ κ x) (p : DifferentiableAt ℝ P x)
    {d : ℝ} (w : HasDerivAt H d (κ x)) :
    fieldDiv (fun y => H (κ y) • P y) x =
      d * fderiv ℝ κ x (P x) + H (κ x) * fieldDiv P x := by
  have l := w.comp_hasFDerivAt x k.hasFDerivAt
  erw [fieldDiv_smul l.differentiableAt p,QSRank.along,l.fderiv]
  rfl

theorem div_level (p : DifferentiableAt ℝ P x) {d : ℝ} (w : HasDerivAt H d (level e D x)) :
    fieldDiv (fun y => H (level e D y) • P y) x =
      d * ⟪P x,e⟫ + H (level e D x) * fieldDiv P x := by
  rw [div_weight (level_deriv e D x).differentiableAt p w,(level_deriv e D x).fderiv,
    real_inner_comm e (P x)]
  rfl

theorem div_ray (k : DifferentiableAt ℝ κ x) (e : Space) :
    fieldDiv (fun y => κ y • e) x = fderiv ℝ κ x e := by
  rw [fieldDiv_smul k (differentiableAt_const _)]
  simp [QSRank.along,fieldDiv,divOp]

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
