/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyCartesian
public import PlasmaLean.Design.CircularCauchySystem

/-! # The vacuum evolution and the remaining curl constraint -/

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

def matrix (h : Plane → ℝ) (i : Fin 3) (x : Plane) :=
  matrices i (fderiv ℝ h x (1,0)) (fderiv ℝ h x (0,1))

def curlZ (B : Space → Space) (p : Space) :=
  fderiv ℝ B p (coordVec 0) 1 - fderiv ℝ B p (coordVec 1) 0

def transverse (B : Space → Space) (p : Space) :=
  fderiv ℝ B p (coordVec 2) 0 = fderiv ℝ B p (coordVec 0) 2 ∧
  fderiv ℝ B p (coordVec 2) 1 = fderiv ℝ B p (coordVec 1) 2

variable {h : Plane → ℝ} {Y : Plane × ℝ → Space} {p : Space}

theorem equations (dh : DifferentiableAt ℝ h (horizontal p))
    (dy : DifferentiableAt ℝ Y (flatten h p))
    (ev : Evolves (matrix h 0) (matrix h 1) Y (flatten h p)) :
    let B := Y ∘ flatten h
    let D := fderiv ℝ Y (flatten h p)
    fieldDiv B p = 0 ∧ transverse B p ∧
    curlZ B p = D ((1,0),0) 1 + fderiv ℝ h (horizontal p) (0,1)*D ((1,0),0) 2 -
      (D ((0,1),0) 0 + fderiv ℝ h (horizontal p) (1,0)*D ((0,1),0) 2) := by
  obtain ⟨a,b,c⟩ := cartesian dh dy
  have m := matrices_eq (fderiv ℝ h (horizontal p) (1,0)) (fderiv ℝ h (horizontal p) (0,1))
    (fderiv ℝ Y (flatten h p) ((1,0),0)) (fderiv ℝ Y (flatten h p) ((0,1),0))
  unfold Evolves matrix at ev
  simp only [flatten] at ev m
  rw [← ev] at m
  dsimp only
  simp only [fieldDiv,divOp_apply,transverse,curlZ,a,b,c,PiLp.sub_apply,PiLp.smul_apply,
    smul_eq_mul,flatten]
  exact ⟨m.2.2,⟨m.1,m.2.1⟩,by rw [m.2.1,m.1]; ring⟩

end Cauchy

end PlasmaLean.Circular.Construction.Flow
