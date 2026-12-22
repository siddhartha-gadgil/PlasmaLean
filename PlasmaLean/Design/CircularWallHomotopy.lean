/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPathEnergy

/-! # The straight homotopy identity for a vacuum field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open MeasureTheory

open scoped RealInnerProductSpace

def slide (D : Space → Space) (t : ℝ) (x : Space) := x + t • D x

def potential (Y D : Space → Space) (t : ℝ) (x : Space) :=
  inner ℝ (Y (slide D t x)) (D x)

theorem slide_deriv {Ω : Set Space} {Y D : Space → Space} {x : Space} {t : ℝ}
    (vac : VacuumField Ω Y) (dd : DifferentiableAt ℝ D x)
    (mem : slide D t x ∈ Ω) (v : Space) :
    HasDerivAt (fun s => inner ℝ (Y (slide D s x)) (v + s • fderiv ℝ D x v))
      (fderiv ℝ (potential Y D t) x v) t := by
  have dy := (vac.analyticOnNhd _ mem).differentiableAt
  have sx : HasFDerivAt (slide D t)
      (ContinuousLinearMap.id ℝ Space + t • fderiv ℝ D x) x :=
    (hasFDerivAt_id x).add (dd.hasFDerivAt.const_smul t)
  have d : HasDerivAt (fun s : ℝ => slide D s x) (D x) t := by
    simpa [slide] using ((hasDerivAt_id' t).smul_const (D x)).const_add x
  have dv : HasDerivAt (fun s : ℝ => v + s • fderiv ℝ D x v) (fderiv ℝ D x v) t := by
    simpa using ((hasDerivAt_id' t).smul_const (fderiv ℝ D x v)).const_add v
  have exp : fderiv ℝ (potential Y D t) x v =
      ⟪Y (slide D t x),fderiv ℝ D x v⟫ +
        ⟪fderiv ℝ Y (slide D t x) (D x),v + t • fderiv ℝ D x v⟫ := by
    have e := fderiv_inner_apply ℝ (dy.comp x sx.differentiableAt) dd v
    rw [fderiv_comp x dy sx.differentiableAt,sx.fderiv] at e
    rw [inner_apply_symm_of_curlOp_eq_zero (vac.curl_eq_zero _ mem) (D x)]
    exact e
  rw [exp]
  exact (dy.hasFDerivAt.comp_hasDerivAt t d).inner ℝ dv

end Persist

end PlasmaLean.Circular.Construction.Flow
