/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRaw
public import PlasmaLean.Theory.Circular.Polar

/-!
# Linear dependence of the mirror alignment on the launch direction

The angle derivatives preserve linearity. At the mirrors the divided
difference is the derivative itself, so the same identities cover the
continuous extensions.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Rotation

private theorem lin_deriv {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ x y, ContDiff ℝ 1 (f x y))
    (hl : ∀ t, Polar.Lin (fun z : Plane => f z.1 z.2 t)) (t : ℝ) :
    Polar.Lin (fun z : Plane => deriv (f z.1 z.2) t) := by
  intro z
  have he : f z.1 z.2 = fun u => z.1 * f 1 0 u + z.2 * f 0 1 u := funext fun u => hl u z
  have hd (x y : ℝ) := ((hf x y).differentiable one_ne_zero t).hasDerivAt
  dsimp only
  rw [he]
  exact (((hd 1 0).const_mul z.1).fun_add ((hd 0 1).const_mul z.2)).deriv

theorem radial_lin (t : ℝ) :
    Polar.Lin (fun z : Plane => Linear.R z.1 z.2 t) := by
  intro z
  simp only [Linear.R,X,Rotation.u,Rotation.v,smul_eq_mul]
  ring

theorem gapSlope_lin (t : ℝ) :
    Polar.Lin (fun z : Plane => gapSlope z.1 z.2 t) := by
  intro z
  simp only [gapSlope,smul_eq_mul]
  have h0 := radial_lin t z
  simp only [smul_eq_mul] at h0
  rw [h0]
  ring

theorem shift_lin (θ t : ℝ) :
    Polar.Lin (fun z : Plane => Align.shift θ (gapSlope z.1 z.2) t) := by
  intro z
  have he : gapSlope z.1 z.2 = fun u => z.1 * gapSlope 1 0 u + z.2 * gapSlope 0 1 u :=
    funext fun u => gapSlope_lin u z
  dsimp only
  rw [he]
  exact Align.shift_linear θ _ _ _ _ _

theorem deriv_radial_lin (t : ℝ) :
    Polar.Lin (fun z : Plane => deriv (Linear.R z.1 z.2) t) :=
  lin_deriv radial_regular radial_lin t

theorem deriv_gapSlope_lin (t : ℝ) :
    Polar.Lin (fun z : Plane => deriv (gapSlope z.1 z.2) t) :=
  lin_deriv gapSlope_regular gapSlope_lin t

theorem deriv_shift_lin (θ t : ℝ) :
    Polar.Lin (fun z : Plane => deriv (Align.shift θ (gapSlope z.1 z.2)) t) :=
  lin_deriv (f := fun x y => Align.shift θ (gapSlope x y))
    (fun _ _ => Align.smooth _ _ 1) (shift_lin θ) t

private theorem residual_lin (θ t : ℝ) :
    Polar.Lin (fun z : Plane => Align.residual θ (gapSlope z.1 z.2) t) := by
  intro z
  simp only [Align.residual,smul_eq_mul]
  have h0 := gapSlope_lin t z
  have h1 := shift_lin θ t z
  simp only [smul_eq_mul] at h0 h1
  rw [h0,h1]
  ring

private theorem divided_lin (θ a t : ℝ) :
    Polar.Lin (fun z : Plane => dslope (Align.residual θ (gapSlope z.1 z.2)) a t) := by
  rcases eq_or_ne t a with rfl|hn
  · simp only [dslope_same]
    exact lin_deriv (f := fun x y => Align.residual θ (gapSlope x y))
      (fun x y => (gapSlope_regular x y).sub
        (contDiff_sin.mul (Align.smooth θ (gapSlope x y) 1))) (residual_lin θ) t
  intro z
  simp only [dslope_of_ne _ hn,slope_def_field,smul_eq_mul]
  have h0 := residual_lin θ t z
  have h1 := residual_lin θ a z
  simp only [smul_eq_mul] at h0 h1
  rw [h0,h1]
  ring

theorem ratio_lin (θ t : ℝ) :
    Polar.Lin (fun z : Plane => Align.ratio θ (gapSlope z.1 z.2) t) := by
  intro z
  simp only [Align.ratio,smul_eq_mul]
  have h0 := divided_lin θ (if t < 0 then -θ else θ) t z
  simp only [smul_eq_mul] at h0
  rw [h0]
  ring

end PlasmaLean.Circular.Construction.Flow
