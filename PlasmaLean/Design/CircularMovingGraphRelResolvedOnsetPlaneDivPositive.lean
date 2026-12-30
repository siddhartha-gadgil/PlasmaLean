/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneRowSmooth

/-! # Divergence of the corrected row where the gas is present -/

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


theorem div_adjust (k : DifferentiableAt ℝ κ x) (cq : DifferentiableAt ℝ Q x) :
    fieldDiv (adjust a κ e Q) x = fieldDiv Q x - a * fderiv ℝ κ x e := by
  have t := k.hasFDerivAt.const_mul a
  have r := t.differentiableAt.smul (differentiableAt_const e)
  unfold adjust
  erw [div_diff cq r,div_ray t.differentiableAt,t.fderiv]
  rfl

theorem div_positive (k : ContDiff ℝ 1 κ)
    (cp : ContDiff ℝ 1 P) (cq : ContDiff ℝ 1 Q) (v : Weights h g η)
    (l : κ x ∈ Ioc 0 η)
    (b : g (κ x) * fieldDiv P x - h (κ x) * fieldDiv Q x = ⟪e,j x⟫) :
    fieldDiv (row a κ e P Q h g) x + ⟪e,j x⟫ =
      deriv h (κ x) * fderiv ℝ κ x (adjust a κ e Q x) -
      deriv g (κ x) * fderiv ℝ κ x (P x) - a * h (κ x) * fderiv ℝ κ x e := by
  have r := k.differentiable one_ne_zero x
  have u := cp.differentiable one_ne_zero x
  have t := (adjust_smooth (a:=a) (e:=e) k cq).differentiable one_ne_zero x
  have m := ((v.hsmooth _ l).differentiableAt one_ne_zero).hasDerivAt
  have n := ((v.gsmooth _ l).differentiableAt one_ne_zero).hasDerivAt
  unfold row
  erw [div_diff ((m.comp_hasFDerivAt x r.hasFDerivAt).differentiableAt.smul t)
    ((n.comp_hasFDerivAt x r.hasFDerivAt).differentiableAt.smul u)]
  change fieldDiv (fun y => h (κ y) • adjust a κ e Q y) x -
    fieldDiv (fun y => g (κ y) • P y) x + _ = _
  rw [div_weight r t m,div_weight r u n,div_adjust r (cq.differentiable one_ne_zero x),← b]
  ring

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
