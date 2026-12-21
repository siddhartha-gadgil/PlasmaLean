/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireSmooth
public import PlasmaLean.Design.CircularCoilCircle

/-! # The current of a thickened planar ring lies in its plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields Real MeasureTheory
open scoped ContDiff Interval

theorem wire_plane {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (y u v : Space) (r b : ℝ) (x : Space) :
    ∃ a c : ℝ, wireCurrent f b (ringPath y u v r) x = a • u + c • v := by
  let w := fun t => wireWeight f (‖x - ringPath y u v r t‖^2)
  have cw : Continuous w := (wireWeight_smooth hf).continuous.comp
    ((continuous_const.sub (ring_smooth y u v r).continuous).norm.pow 2)
  have cu : Continuous (fun t => (w t * (r * -sin t)) • u) := by fun_prop
  have cv : Continuous (fun t => (w t * (r * cos t)) • v) := by fun_prop
  simp only [wireCurrent,ring_deriv,smul_add,smul_smul]
  rw [intervalIntegral.integral_add (cu.intervalIntegrable _ _) (cv.intervalIntegrable _ _),
    intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,smul_add,
    smul_smul,smul_smul]
  exact ⟨_,_,rfl⟩

theorem ring_radius {u v : Space} {r : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : inner ℝ u v = 0) (hr : 0 < r) (y : Space) (t : ℝ) :
    ‖ringPath y u v r t - y‖ = r := by
  rw [ringPath,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have h : ‖cos t • u + sin t • v‖ = 1 := by
    have sq : ‖cos t • u + sin t • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
        norm_smul,norm_smul,hu,hv,Real.norm_eq_abs,Real.norm_eq_abs]
      simpa only [mul_one,sq_abs,mul_zero,add_zero] using
        (show cos t ^ 2 + sin t ^ 2 = 1 by rw [add_comm,sin_sq_add_cos_sq])
    nlinarith [norm_nonneg (cos t • u + sin t • v)]
  rw [h,mul_one]

end PlasmaLean.Circular.CoilControl
