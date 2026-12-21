/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyReal

/-! # Cartesian graph coordinates for the vacuum Cauchy data -/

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

def horizontal : Space →L[ℝ] Plane :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

def face (h : Plane → ℝ) (x : Plane) : Space := WithLp.toLp 2 ![x.1,x.2,h x]

def flatten (h : Plane → ℝ) (p : Space) : Plane × ℝ :=
  (horizontal p,p 2 - h (horizontal p))

theorem horizontal_face (h : Plane → ℝ) (x : Plane) : horizontal (face h x) = x := rfl

theorem flatten_face (h : Plane → ℝ) (x : Plane) : flatten h (face h x) = (x,0) := by
  change (x,h x-h x) = _
  rw [sub_self]

theorem flatten_diff {h : Plane → ℝ} {p : Space} (dh : DifferentiableAt ℝ h (horizontal p)) :
    HasFDerivAt (flatten h) (horizontal.prod (EuclideanSpace.proj 2 -
      (fderiv ℝ h (horizontal p)).comp horizontal)) p :=
  horizontal.hasFDerivAt.prodMk ((EuclideanSpace.proj 2).hasFDerivAt.sub
    (dh.hasFDerivAt.comp p horizontal.hasFDerivAt))

theorem flatten_smooth {h : Plane → ℝ} {p : Space} (dh : ContDiffAt ℝ 2 h (horizontal p)) :
    ContDiffAt ℝ 2 (flatten h) p :=
  horizontal.contDiff.contDiffAt.prodMk ((EuclideanSpace.proj 2).contDiff.contDiffAt.sub
    (dh.comp p horizontal.contDiff.contDiffAt))

theorem face_split (p : Space) (h : Plane → ℝ) :
    p = face h (horizontal p) + (flatten h p).2 • coordVec 2 := by
  ext i
  fin_cases i <;> simp [face,flatten,horizontal,coordVec]

end Cauchy

end PlasmaLean.Circular.Construction.Flow
