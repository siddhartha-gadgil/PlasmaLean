/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularThirdTensor
public import PlasmaLean.Design.CircularThirdRadial
public import PlasmaLean.Theory.Circular.Linear

/-!
# Quartic twist in the rotating frame

The four powers of the inverse square root cancel the strength squared.
Two angle doublings then cancel the twelfth harmonic.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Axis
open Real Rotation

/-- Cubic magnetic forcing evaluated on a first-order transverse solution. -/
def quarticForce (k x y t : ℝ) : ℝ × ℝ :=
  cubicVector (4*k*(2-cos t)^2*sin (12*t)) (-4*k*(2-cos t)^2*cos (12*t))
    (Linear.R x y t) (Linear.Z x y t)

private theorem rotate_square (a x y : ℝ) :
    (cos a*x+sin a*y)^2-(-sin a*x+cos a*y)^2 =
      cos (2*a)*(x^2-y^2)+sin (2*a)*(2*x*y) ∧
    2*(cos a*x+sin a*y)*(-sin a*x+cos a*y) =
      -sin (2*a)*(x^2-y^2)+cos (2*a)*(2*x*y) := by
  rw [cos_two_mul',sin_two_mul]
  constructor <;> ring

private theorem rotate_fourth (a x y : ℝ) :
    cos (2*(2*a))*((x^2-y^2)^2-(2*x*y)^2)+sin (2*(2*a))*(2*(x^2-y^2)*(2*x*y)) =
      (cos a*x+sin a*y)^4-6*(cos a*x+sin a*y)^2*(-sin a*x+cos a*y)^2+
        (-sin a*x+cos a*y)^4 := by
  rw [← (rotate_square (2*a) (x^2-y^2) (2*x*y)).1,
    ← (rotate_square a x y).1,← (rotate_square a x y).2]
  generalize cos a*x+sin a*y = u
  generalize -sin a*x+cos a*y = v
  ring

private theorem scaled_wedge (k x y r a : ℝ) (hr : r ≠ 0) :
    let F := cubicVector (4*k*(r^2)^2*sin a) (-4*k*(r^2)^2*cos a) (x/r) (y/r)
    y*(F.1/r) - x*(F.2/r) =
      4*k*(cos a*((x^2-y^2)^2-(2*x*y)^2)+sin a*(2*(x^2-y^2)*(2*x*y))) := by
  simp only [cubicVector]
  field_simp
  ring

/-- Signed transverse area contribution of the quartic control. -/
theorem quartic_wedge (k x y t : ℝ) :
    let F := quarticForce k x y t
    let U := Rotation.u 3 (5/2) omega x y t
    let V := Rotation.v 3 (5/2) omega x y t
    Rotation.Y 3 (5/2) omega x y t * (F.1/√(2-cos t)) -
      Rotation.X 3 (5/2) omega x y t * (F.2/√(2-cos t)) = 4*k*(U^4-6*U^2*V^2+V^4) := by
  let X₀ := Rotation.X 3 (5/2) omega x y t
  let Y₀ := Rotation.Y 3 (5/2) omega x y t
  have hp : 0 < 2-cos t := by linarith [cos_le_one t]
  have h := scaled_wedge k X₀ Y₀ _ (12*t) (sqrt_pos.mpr hp).ne'
  rw [sq_sqrt hp.le,show 12*t = 2*(2*(3*t)) by ring,rotate_fourth] at h
  have hu : cos (3*t)*X₀+sin (3*t)*Y₀ = Rotation.u 3 (5/2) omega x y t := by
    unfold X₀ Y₀ Rotation.X Rotation.Y
    linear_combination Rotation.u 3 (5/2) omega x y t * sin_sq_add_cos_sq (3*t)
  have hv : -sin (3*t)*X₀+cos (3*t)*Y₀ = Rotation.v 3 (5/2) omega x y t := by
    unfold X₀ Y₀ Rotation.X Rotation.Y
    linear_combination Rotation.v 3 (5/2) omega x y t * sin_sq_add_cos_sq (3*t)
  rw [hu,hv,show 2*(2*(3*t)) = 12*t by ring] at h
  exact h


open PolynomialField Vacuum Design.RationalStellarator

/-- The control tail leaves the entire field Hessian on the axis unchanged. -/
theorem tail_second_zero (k : ℝ) (b : Control.Program) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (field (Control.tail k b))) (circle t) = 0 :=
  second_zero (tail_harmonic k b) (fun s => (tail_zero k b s).2) t
    (tail_second k b t).1 (tail_second k b t).2

/-- The third-order field correction on the linearized trajectory is
purely transverse and exactly the prescribed forcing. -/
theorem tail_force (k : ℝ) (b : Control.Program) (x y t : ℝ) :
    let u := Linear.R x y t • circle t + Linear.Z x y t • coordVec 2
    let v := (1/6:ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (field (Control.tail k b)))) (circle t) u u u
    angular t v = 0 ∧ (radial t v, v 2) = quarticForce k x y t := by
  obtain ⟨hr,hv⟩ := tail_radial k b t
  exact transverse_cubic (tail_harmonic k b) (smooth_three _) (tail_second_zero k b) t
    (Linear.R x y t) (Linear.Z x y t) (4*k*(2-cos t)^2*sin (12*t)) (-4*k*(2-cos t)^2*cos (12*t))
    (hr.trans (by ring)) (hv.trans (by ring))

end PlasmaLean.Circular.Axis
