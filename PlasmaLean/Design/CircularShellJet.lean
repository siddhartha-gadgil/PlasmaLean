/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellDomains

/-! # First derivative of a suspended surface in a time chart -/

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

def labelLin (k : ℤ) (ω : ℝ) : Plane →L[ℝ] ℝ :=
  ((k:ℝ) - ω/(2*π)) • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ

def tangentLin (k : ℤ) (ω : ℝ) (v : Plane) : Plane →L[ℝ] ℝ × Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.toSpanSingleton ℝ v).comp (labelLin k ω))

theorem tangent_cont (k : ℤ) : Continuous (fun q : ℝ × Plane => tangentLin k q.1 q.2) := by
  have c : Continuous (fun q : ℝ × Plane => labelLin k q.1) := by unfold labelLin; fun_prop
  have s : Continuous (fun q : ℝ × Plane => ContinuousLinearMap.toSpanSingleton ℝ q.2) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := Plane)).continuous.comp continuous_snd
  exact (ContinuousLinearMap.prodL ℝ).continuous.comp
    ((continuous_const (y := ContinuousLinearMap.snd ℝ ℝ ℝ)).prodMk (s.clm_comp c))

def timeChart (G : ℝ × Plane → Space) (k : ℤ) (ω : ℝ) (Z : ℝ → Plane) (p : Plane) :=
  G (p.2,Z (labelLin k ω p))

theorem time_deriv {G : ℝ × Plane → Space} {k : ℤ} {ω : ℝ} {Z : ℝ → Plane} {p : Plane}
    (dg : DifferentiableAt ℝ G (p.2,Z (labelLin k ω p)))
    (dz : DifferentiableAt ℝ Z (labelLin k ω p)) :
    fderiv ℝ (timeChart G k ω Z) p =
      (fderiv ℝ G (p.2,Z (labelLin k ω p))).comp
        (tangentLin k ω (deriv Z (labelLin k ω p))) := by
  have e := dz.hasDerivAt.hasFDerivAt.comp p (labelLin k ω).hasFDerivAt
  exact (dg.hasFDerivAt.comp p ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk e)).fderiv

end Persist

end PlasmaLean.Circular.Construction.Flow
