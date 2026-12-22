/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCutMoments

/-! # Derivative of the correction to a smooth angular representative -/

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

def phaseDiff (a b θ : ℝ) := arctan ((b*cos θ - a*sin θ) / (a*cos θ + b*sin θ))

theorem phase_deriv {a b θ : ℝ → ℝ} {x u v t : ℝ} (da : HasDerivAt a u x)
    (db : HasDerivAt b v x) (dt : HasDerivAt θ t x)
    (pos : 0 < a x * cos (θ x) + b x * sin (θ x)) :
    HasDerivAt (fun y => phaseDiff (a y) (b y) (θ y))
      ((a x ^ 2 + b x ^ 2)⁻¹ * (a x * v - b x * u) - t) x := by
  have n := (db.mul dt.cos).sub (da.mul dt.sin)
  have d := (da.mul dt.cos).add (db.mul dt.sin)
  have r := (n.div d pos.ne').arctan
  convert r using 1
  · rfl
  dsimp only [Pi.div_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  let A := a x * cos (θ x) + b x * sin (θ x)
  let B := b x * cos (θ x) - a x * sin (θ x)
  have sq : A^2+B^2 = a x ^ 2 + b x ^ 2 := by
    unfold A B
    linear_combination (a x ^ 2 + b x ^ 2) * sin_sq_add_cos_sq (θ x)
  have pa : 0 < A := pos
  have h : 1 + (B/A)^2 = (a x ^ 2 + b x ^ 2)/A^2 := by
    rw [← sq,div_pow,add_div,div_self (by positivity)]
  have q : 0 < a x ^ 2 + b x ^ 2 := sq ▸ (by positivity : 0 < A^2+B^2)
  rw [h]
  change _ = _ * ((_ * A - B * _) / A^2)
  field_simp
  unfold A B
  linear_combination -(a x * v - b x * u - t * (a x^2+b x^2)) * sin_sq_add_cos_sq (θ x)

end Persist

end PlasmaLean.Circular.Construction.Flow
