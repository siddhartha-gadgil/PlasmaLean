/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapCompare
public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterial

/-! # Physical and reference energy of a fixed flux -/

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

namespace Gap

open Material WallVacuum

variable {D W : Set Space} {B Y V X Z : Space → Space}
    {R : ℝ → Space ≃ₜ Space} {t s : ℝ} {x : Space} {I : Set ℝ}

variable {a b : Space} {L r m : ℝ}

def normSq (D : Set Space) (R : ℝ → Space ≃ₜ Space) (Z : Space → Space) (t : ℝ) :=
  ∫ x in D, form R t x (Z x) (Z x)

theorem positive (w : Chart W V (R t)) (x : Space) : 0 < J R t x := by
  rw [J,F,w.jac]
  exact w.pos x

theorem pair_pull (w : Chart W V (R t)) (X Y : Space → Space) (x : Space) :
    |(fderiv ℝ (R t) x).det| • ⟪pushField (R t) X (R t x),pushField (R t) Y (R t x)⟫ =
      form R t x (X x) (Y x) := by
  have h : 0 < (fderiv ℝ (R t) x).det := positive w x
  simp only [form,F,J,pushField,Homeomorph.symm_apply_apply,smul_eq_mul,
    real_inner_smul_left,real_inner_smul_right,abs_of_pos h]
  field_simp

theorem form_integral (md : MeasurableSet D) (w : Chart W V (R t)) (X Y : Space → Space) :
    (∫ x in (R t) '' D, ⟪pushField (R t) X x,pushField (R t) Y x⟫) =
      ∫ x in D, form R t x (X x) (Y x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md
    (fun x _ => (w.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt)
    (R t).injective.injOn]
  exact setIntegral_congr_fun md fun x _ => pair_pull w X Y x

theorem energy (md : MeasurableSet D) (w : Chart W V (R t)) (Z : Space → Space) :
    Load.energy (R t '' D) (pushField (R t) Z) = normSq D R Z t := by
  simpa only [Load.energy,normSq,real_inner_self_eq_norm_sq] using form_integral md w Z Z

theorem form_integrable (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (w : Chart W V (R t)) (p : MemLp X 2 (volume.restrict D))
    (q : MemLp Y 2 (volume.restrict D)) :
    IntegrableOn (fun x => form R t x (X x) (Y x)) D := by
  have c : ContDiff ℝ 1 (R t) := w.smooth.of_le (by norm_num)
  have d : ContDiff ℝ 1 (R t).symm := w.backward.of_le (by norm_num)
  have h := pair_int (transport_mem cp md c d p) (transport_mem cp md c d q)
  have a := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md
    (fun x _ => (c.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (R t).injective.injOn _).mp h
  exact a.congr (Eventually.of_forall (pair_pull w X Y))

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
