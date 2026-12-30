/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaleChain

/-! # Chain-rule bound from partial derivatives -/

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

variable {m α ρ D r R M N ε : ℝ} {χ : ℝ → ℝ} {ℓ : Space → Space}
    {a : Space → Space → ℝ} {f : Response} {w : Ray} {p : Space} {ξ : ℝ}

open Rel.Collision
namespace Scale

theorem response_bound (h : Approximation r R M N ε f)
    {x y z : Space → ℝ} (a : DifferentiableAt ℝ x p) (b : DifferentiableAt ℝ y p)
    (c : DifferentiableAt ℝ z p) {U : ℝ}
    (h₁ : |deriv (fun t => f t (y p) (z p)) (x p)| ≤ U)
    (h₂ : |deriv (fun t => f (x p) t (z p)) (y p)| ≤ U)
    (h₃ : |deriv (f (x p) (y p)) (z p)| ≤ U) :
    ‖fderiv ℝ (fun q => f (x q) (y q) (z q)) p‖ ≤
      (‖fderiv ℝ x p‖ + ‖fderiv ℝ y p‖ + ‖fderiv ℝ z p‖) * U := by
  have u := (abs_nonneg _).trans h₃
  let d := fderiv ℝ (row f) (x p,y p,z p)
  have t : HasFDerivAt (fun q => f (x q) (y q) (z q))
      (d.comp ((fderiv ℝ x p).prod ((fderiv ℝ y p).prod (fderiv ℝ z p)))) p :=
    ((h.smooth.differentiable (by simp) (x p,y p,z p)).hasFDerivAt.comp
      (f:=fun q => (x q,y q,z q)) p
    (a.hasFDerivAt.prodMk (b.hasFDerivAt.prodMk c.hasFDerivAt)))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have bound {s : ℝ} (w : |s| ≤ U) (X : Space →L[ℝ] ℝ) : ‖X v*s‖ ≤ ‖X‖*‖v‖*U := by
    rw [norm_mul,Real.norm_eq_abs s]
    exact mul_le_mul (X.le_opNorm _) w (abs_nonneg _) (by positivity)

  rw [t.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.prod_apply]
  unfold d
  rw [parts h]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (bound h₁ _) (bound h₂ _))) (bound h₃ _)).trans_eq ?_)
  ring

end Scale

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
