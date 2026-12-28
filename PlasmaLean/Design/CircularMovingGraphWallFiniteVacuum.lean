/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdmissible
public import PlasmaLean.Design.CircularMovingGraphWallMinimum

/-! # Magnetic energy on the actual moving vacuum region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

open WallVacuum

variable {D W : Set Space} {B X Y V : Space → Space} {Φ : Space ≃ₜ Space}

/-- The reference integral is exactly the change in physical magnetic
energy for the pushed field. Applicable also to rough field increments. -/
theorem vacuum_change (md : MeasurableSet D) (c : ContDiff ℝ 2 V)
    (w : Chart W V Φ) (B X : Space → Space) (γ : ℝ) :
    excess D V B X (fun _ => 1) 0 γ =
      Load.energy (Φ '' D) (pushField Φ (B+X)) - Load.energy D B := by
  have d (x : Space) (_ : x ∈ D) :=
    (w.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  have e : ⇑Φ = id + V := funext w.chart
  unfold excess Load.energy
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md d Φ.injective.injOn]
  congr 1
  · apply setIntegral_congr_fun md
    intro x hx
    have pos := w.pos x
    have df (a) : fderiv ℝ Φ x a = a + fderiv ℝ V x a := by
      rw [e,fderiv_add (differentiableAt_id (𝕜:=ℝ)) (c.differentiable (by norm_num) x),fderiv_id]
      rfl
    simp only [stored,zero_mul,mul_zero,zero_div,add_zero,pushField,Φ.symm_apply_apply,
      w.jac x,abs_of_pos pos,df,Pi.add_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),
      smul_eq_mul]
    field_simp
  · simp [initial]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
