/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchySolve

/-! # Real parts of vector data and transverse coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

abbrev Vector3 := Fin 3 → ℂ

def project : Vector3 →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i))

def liftVector (v : Space) : Vector3 := fun i => (v i : ℂ)

theorem project_lift (v : Space) : project (liftVector v) = v := rfl

theorem project_smul (c : ℂ) (v : Space) : project (c • liftVector v) = c.re • v := by
  ext i
  change (c * (v i : ℂ)).re = c.re * v i
  simp [Complex.mul_re]

def base : Plane →L[ℝ] Angles :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

def chart : (Plane × ℝ) →L[ℝ] Angles × ℂ :=
  (base.comp (ContinuousLinearMap.fst ℝ Plane ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ Plane ℝ))

def restrict (F : Angles × ℂ → Vector3) := project ∘ F ∘ chart

theorem restrict_deriv {F : Angles × ℂ → Vector3} {p : Plane × ℝ}
    (d : DifferentiableAt ℂ F (chart p)) (v : Plane × ℝ) :
    fderiv ℝ (restrict F) p v = project (fderiv ℂ F (chart p) (chart v)) := by
  have h := project.hasFDerivAt.comp p
    ((d.hasFDerivAt.restrictScalars ℝ).comp p chart.hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv v

end Cauchy

end PlasmaLean.Circular.Construction.Flow
