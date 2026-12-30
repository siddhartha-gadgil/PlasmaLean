/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMeridian
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # A product with a locally twice differentiable angular profile -/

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

theorem differentiable_deriv {f : ℝ → ℝ} {x : ℝ} (c : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  have d : ContDiffAt ℝ 1 (deriv f) x :=
    (c.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c:=(1:ℝ)))
  exact d.differentiableAt (by simp)

theorem second (c d : ℝ) {A Z f : ℝ → ℝ} (a : ContDiff ℝ 2 A)
    (z : ContDiff ℝ 2 Z) (u : ContDiffAt ℝ 2 f (Z 0)) :
    deriv (deriv (fun x => c + d * A x * f (Z x))) 0 =
      d * (deriv (deriv A) 0 * f (Z 0) +
        deriv f (Z 0) * (2 * deriv A 0 * deriv Z 0 + A 0 * deriv (deriv Z) 0) +
        A 0 * deriv (deriv f) (Z 0) * (deriv Z 0)^2) := by
  have ha (x : ℝ) := (a.differentiable (by simp) x).hasDerivAt
  have hz (x : ℝ) := (z.differentiable (by simp) x).hasDerivAt
  have near : deriv (fun x => c + d * A x * f (Z x)) =ᶠ[𝓝 0]
      fun x => d * deriv A x * f (Z x) + d * A x * (deriv f (Z x) * deriv Z x) := by
    filter_upwards [(z.continuous.tendsto 0).eventually (u.eventually (by simp))] with x b
    exact (((ha x).const_mul d).mul
      ((b.differentiableAt (by simp)).hasDerivAt.comp x (hz x))).const_add c |>.deriv
  have za := (differentiable_deriv (z.contDiffAt (x:=0))).hasDerivAt
  have aa := (differentiable_deriv (a.contDiffAt (x:=0))).hasDerivAt
  have ff := (u.differentiableAt (by simp)).hasDerivAt.comp 0 (hz 0)
  have fa := (differentiable_deriv u).hasDerivAt.comp 0 (hz 0)
  rw [near.deriv_eq]
  exact (((aa.const_mul d).mul ff).add
    (((ha 0).const_mul d).mul (fa.mul za))).deriv.trans (by simp [Function.comp_def]; ring)

end Lap

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
