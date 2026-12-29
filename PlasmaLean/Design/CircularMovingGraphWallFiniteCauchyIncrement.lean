/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyStep

/-! # Exact energy increment including the change of metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

theorem increment_scalar {h δ m n f g y : ℝ} (p : 0 < h) (d : δ ≠ 0)
    (e : y = f + δ*g) :
    (n*y*y - m*f*f)/δ - 2*(m*f*g) =
      (n-m)/δ*y*y + (δ/h^2*m)*(h*g)*(h*g) := by
  rw [e]
  field_simp
  ring

theorem increment_integral {m n f g y : Space → ℝ} {h δ : ℝ}
    (p : 0 < h) (d : δ ≠ 0) (e : ∀ x, y x = f x + δ*g x)
    (cm : ContDiff ℝ ∞ m) (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (cy : ContDiff ℝ ∞ y) (kf : HasCompactSupport f) (ky : HasCompactSupport y)
    (c : ContDiff ℝ ∞ (fun x => (n x - m x)/δ))
    (i : Integrable (fun x => (n x - m x)/δ*y x*y x))
    (j : Integrable (fun x => (δ/h^2*m x)*(h*g x)*(h*g x))) :
    (cross n y y - cross m f f)/δ - 2 * cross m f g =
      cross (fun x => (n x-m x)/δ) y y +
        cross (fun x => δ/h^2*m x) (fun x => h*g x) (fun x => h*g x) := by
  have cn : ContDiff ℝ ∞ n := by
    have h' : n = fun x => (n x - m x)/δ * δ + m x := by
      funext x
      rw [div_mul_cancel₀ _ d,sub_add_cancel]
    rw [h']
    exact (c.mul contDiff_const).add cm
  have a := cross_int cn cy cy ky
  have b := cross_int cm cf cf kf
  have r := cross_int cm cf cg kf
  unfold cross
  erw [←integral_sub a b,←integral_div,←integral_const_mul,←integral_add i j,
    ←integral_sub ((a.sub b).div_const δ) (r.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with x
  exact increment_scalar p d (e x)


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
