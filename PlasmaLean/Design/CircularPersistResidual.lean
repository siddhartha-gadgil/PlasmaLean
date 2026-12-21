/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistHolLaw

/-! # Residual for varying the rotation on a fixed complex strip -/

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

open RotationSeries

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {Y : ℝ → Plane} {X : ℂ → Angles} {Ω : ℝ}

theorem residual_bound {d M : ℝ}
    (bd : ∀ z : ℂ, |z.im| < d → AnalyticAt ℂ X z ∧ ‖deriv X z‖ ≤ M)
    (eq : ∀ z : ℂ, |z.im| < d → P (X z) = X (z+Ω))
    (ω : ℝ) (z : ℂ) (hz : |z.im| < d) :
    ‖residual P X ω z‖ ≤ M*|ω-Ω| := by
  have cv : Convex ℝ {z : ℂ | |z.im| < d} := by
    rw [show {z : ℂ | |z.im| < d} = Complex.imCLM ⁻¹' Ioo (-d) d by
      ext x; exact abs_lt (a := x.im) (b := d)]
    exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have h := cv.norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (bd y hy).1.differentiableAt) (fun y hy => (bd y hy).2)
    (show z+ω ∈ {u : ℂ | |u.im| < d} by simpa using hz)
    (show z+Ω ∈ {u : ℂ | |u.im| < d} by simpa using hz)
  rw [RotationSeries.residual,eq z hz,abs_sub_comm]
  simpa [← Complex.ofReal_sub] using h

end Persist

end PlasmaLean.Circular.Construction.Flow
