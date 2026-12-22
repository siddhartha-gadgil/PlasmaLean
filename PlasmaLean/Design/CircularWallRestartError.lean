/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallUnique

/-! # Restart residual for a displaced launch point and changed rotation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



theorem CanonicalData.restart_error {P : Angles → Angles} {X : ℂ → Angles}
    {Ω b M ε e J R : ℝ} {a : Angles} (h : CanonicalData P X Ω b M ε e J R)
    (eq : ∀ z : ℂ, |z.im| < b → P (X z)+a = X (z+Ω))
    {w : Angles} (hw : ‖w‖ ≤ R) (ω : ℝ) (z : ℂ) (hz : |z.im| < b) :
    ‖residual (fun x => P x+a) (fun t => X t+w) ω z‖ ≤
      (M+J*R+1)*‖w‖+M*|ω-Ω| := by
  have cv : Convex ℝ {z : ℂ | |z.im| < b} := by
    rw [show {z : ℂ | |z.im| < b} = Complex.imCLM ⁻¹' Ioo (-b) b by
      ext x; exact abs_lt (a := x.im) (b := b)]
    exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have shift : ‖X (z+Ω) - X (z+ω)‖ ≤ M*|ω-Ω| := by
    have l := cv.norm_image_sub_le_of_norm_deriv_le
      (fun y hy => h.hol y hy) (fun y hy => h.tangent y hy)
      (show z+Ω ∈ {u : ℂ | |u.im| < b} by simpa using hz)
      (show z+ω ∈ {u : ℂ | |u.im| < b} by simpa using hz)
    rw [norm_sub_rev]
    simpa [← Complex.ofReal_sub] using l
  have disp : ‖P (X z+w)-P (X z)‖ ≤ J*‖w‖^2 + M*‖w‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P (X z)+jac P X z w) _).trans ?_
    rw [add_sub_cancel_left]
    exact add_le_add (h.taylor hz le_rfl hw)
      (((jac P X z).le_opNorm w).trans (mul_le_mul_of_nonneg_right
        (h.derivative z hz) (norm_nonneg w)))
  have id : residual (fun x => P x+a) (fun t => X t+w) ω z =
      (P (X z+w)-P (X z)-w)+(X (z+Ω)-X (z+ω)) := by
    rw [residual,← eq z hz]
    abel
  rw [id]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) shift)
  have j := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (norm_nonneg w)) h.pj
  linarith

end PlasmaLean.Circular.Construction.Flow.RotationSeries
