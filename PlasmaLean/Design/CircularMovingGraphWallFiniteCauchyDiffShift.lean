/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyDiffScalar

/-! # Centered differences commute with every spatial derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {f : Space → ℝ} (w : List (Fin 3))

theorem D_shift (c : ContDiff ℝ ∞ f) (q : Space) :
    D w (fun x => f (x+q)) = fun x => D w f (x+q) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext x
    simp only [D,ih]
    have e : HasFDerivAt (fun y => D w f (y+q)) (fderiv ℝ (D w f) (x+q)) x := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using
        (((smooth_D w c).differentiable (by simp) (x+q)).hasFDerivAt.comp x
          ((hasFDerivAt_id (𝕜:=ℝ) x).add_const q))
    rw [e.fderiv]

theorem centered_eq (h : ℝ) (a : Fin 3) (f : Space → ℝ) :
    centered h a f = (fun x => (2*h)⁻¹ * f (x + h • coordVec a)) +
      (fun x => -(2*h)⁻¹ * f (x + -(h • coordVec a))) := by
  funext x
  rw [centered,Pi.add_apply,sub_eq_add_neg (a:=x),div_eq_mul_inv]
  ring

theorem smooth_centered (c : ContDiff ℝ ∞ f) (h : ℝ) (a : Fin 3) :
    ContDiff ℝ ∞ (centered h a f) := by
  rw [centered_eq]
  exact (contDiff_const.mul (c.comp (contDiff_id.add contDiff_const))).add
    (contDiff_const.mul (c.comp (contDiff_id.add contDiff_const)))

theorem D_centered (c : ContDiff ℝ ∞ f) (h : ℝ) (a : Fin 3) :
    D w (centered h a f) = centered h a (D w f) := by
  have t (q : Space) : ContDiff ℝ ∞ (fun x => f (x+q)) :=
    c.comp (contDiff_id.add contDiff_const)
  rw [centered_eq,D_add _ (contDiff_const.mul (t _)) (contDiff_const.mul (t _)),
    D_scale _ (t _),D_scale _ (t _),D_shift _ c,D_shift _ c,centered_eq]


end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
