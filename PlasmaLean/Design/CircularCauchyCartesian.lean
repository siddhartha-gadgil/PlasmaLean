/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyGraph

/-! # Physical derivatives of a transverse solution over a graph -/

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

variable {h : Plane → ℝ} {Y : Plane × ℝ → Space} {p : Space}

theorem cartesian (dh : DifferentiableAt ℝ h (horizontal p))
    (dY : DifferentiableAt ℝ Y (flatten h p)) :
    let L := fderiv ℝ (Y ∘ flatten h) p
    let D := fderiv ℝ Y (flatten h p)
    L (coordVec 0) = D ((1,0),0) - fderiv ℝ h (horizontal p) (1,0) • D (0,1) ∧
    L (coordVec 1) = D ((0,1),0) - fderiv ℝ h (horizontal p) (0,1) • D (0,1) ∧
    L (coordVec 2) = D (0,1) := by
  let D := fderiv ℝ Y (flatten h p)
  have eq (i : Fin 3) :
      fderiv ℝ (Y ∘ flatten h) p (coordVec i) =
        D (horizontal (coordVec i),coordVec i 2 - fderiv ℝ h (horizontal p) (horizontal (coordVec i))) :=
    DFunLike.congr_fun (dY.hasFDerivAt.comp p (flatten_diff dh)).fderiv _
  have de (v : Plane) (a : ℝ) : D (v,-a) = D (v,0) - a • D (0,1) := by
    rw [← map_smul,← map_sub]
    simp
  dsimp only
  rw [eq,eq,eq]
  have a : horizontal (coordVec 0) = (1,0) := by simp [horizontal,coordVec]
  have b : horizontal (coordVec 1) = (0,1) := by simp [horizontal,coordVec]
  have c : horizontal (coordVec 2) = 0 := by ext <;> simp [horizontal,coordVec]
  rw [a,b,c]
  simp [coordVec,de,D]

end Cauchy

end PlasmaLean.Circular.Construction.Flow
