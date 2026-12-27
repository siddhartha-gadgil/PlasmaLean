/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionCoordinates

/-! # Smooth global incident momentum coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness of the positive mass-shell root, allowing the rest energy to vary. -/
theorem smooth_H {m : E → ℝ} {p : E → Space}
    (a : ContDiff ℝ ∞ m) (b : ContDiff ℝ ∞ p) (c : ∀ x, 0 < m x) :
    ContDiff ℝ ∞ (fun x => H (m x) (p x)) :=
  ((a.pow 2).add (b.norm_sq ℝ)).sqrt fun x =>
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (c x)) (sq_nonneg _)).ne'

/-- Boosted momentum depends smoothly on all frame and product parameters. -/
theorem smooth_boost {f : E → Frame} {e : E → ℝ} {w : E → Space}
    (p : ContDiff ℝ ∞ (fun x => (f x).P)) (u : ContDiff ℝ ∞ (fun x => (f x).U))
    (v : ContDiff ℝ ∞ (fun x => (f x).W)) (a : ContDiff ℝ ∞ e) (b : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => (f x).momentum (e x) (w x)) := by
  have d := (p.inner ℝ b).div (u.add v)
    (fun x => (add_pos (f x).lab_pos (f x).center_pos).ne')
  have q := (a.add d).div v (fun x => (f x).center_pos.ne')
  exact b.add (q.smul p)

/-- The map from arbitrary lab momenta to total and center momenta is smooth. -/
theorem smooth_toCenter : ContDiff ℝ ∞ toCenter := by
  have p : ContDiff ℝ ∞ (fun x : Space × Space => x.1+x.2) := contDiff_fst.add contDiff_snd
  have d := smooth_H (p := fun x : Space × Space => x.1) contDiff_const contDiff_fst
    (fun _ => positive.1)
  have t := smooth_H (p := fun x : Space × Space => x.2) contDiff_const contDiff_snd
    (fun _ => positive.2.1)
  have v : ContDiff ℝ ∞ (fun x => (labFrame x).W) := by
    apply (((d.add t).pow 2).sub (p.norm_sq ℝ)).sqrt
    intro x
    exact (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (labFrame x).lab_pos.le).mpr
      (pair_timelike x))).ne'
  exact p.prodMk (smooth_boost (f := fun x => (labFrame x).reverse)
    p.neg (d.add t) v d contDiff_fst)

/-- Smooth inverse on the entire momentum product, before imposing incident gates. -/
theorem smooth_toLab : ContDiff ℝ ∞ toLab := by
  have d := smooth_H (p := fun x : Space × Space => x.2) contDiff_const contDiff_snd
    (fun _ => positive.1)
  have t := smooth_H (p := fun x : Space × Space => -x.2) contDiff_const contDiff_snd.neg
    (fun _ => positive.2.1)
  have v : ContDiff ℝ ∞ (fun x => (centerFrame x).W) := d.add t
  have u : ContDiff ℝ ∞ (fun x => (centerFrame x).U) :=
    smooth_H v contDiff_fst (fun x => (centerFrame x).center_pos)
  exact (smooth_boost (f := centerFrame) contDiff_fst u v d contDiff_snd).prodMk
    (smooth_boost (f := centerFrame) contDiff_fst u v t contDiff_snd.neg)

/-- The two coordinate Jacobians are nonzero reciprocals. -/
theorem incoming_jacobian (x : Space × Space) :
    (fderiv ℝ toLab (toCenter x)).det * (fderiv ℝ toCenter x).det = 1 := by
  have d := fderiv_comp x (smooth_toLab.differentiable (by simp) (toCenter x))
    (smooth_toCenter.differentiable (by simp) x)
  have e : toLab ∘ toCenter = id := funext toLab_toCenter
  rw [e,fderiv_id] at d
  rw [ContinuousLinearMap.det,ContinuousLinearMap.det,← LinearMap.det_comp]
  exact (congrArg ContinuousLinearMap.det d.symm).trans LinearMap.det_id

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
