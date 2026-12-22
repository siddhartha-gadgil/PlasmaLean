/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallHodgeShellEndpoints

/-! # Magnetic bulk energy as an integral on the displaced region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem RegionStep.bulk_zero {γ : ℝ} {u : RegionStep γ} {D E : Set Space}
    {Φ : Space ≃ₜ Space} {Y B : Space → Space} (reg : ContDiff ℝ 1 Φ)
    (m : u.Mapped D E Y) (p : u.p = 0) (eb : u.B = B ∘ Φ) (ex : u.X = Y ∘ Φ)
    (ej : u.J = fun y => |(fderiv ℝ Φ y).det|) (μ : ℝ) :
    u.bulk μ = ∫ x in Φ '' D, ‖B x - Y x‖^2 := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume m.measurable
    (fun x _ => (reg.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    Φ.injective.injOn]
  simp [bulk,m.measure,p,eb,ex,ej]

end Persist

end PlasmaLean.Circular.Construction.Flow
