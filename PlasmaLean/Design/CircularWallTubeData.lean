/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallInvariant

/-! # Canonical bounds from a complex tube around the central circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

open Persist Metric

structure CanonicalTube (P : Angles → Angles) (F : Plane → Plane) (α w N J R : ℝ) : Prop where
  pn : 2 ≤ N
  pj : 0 ≤ J
  pr : 0 < R
  deg : ∀ x, P (x+((2*π,0):Angles)) = P x+((2*π,0):Angles)
  agree : ∀ x, P (embedPoint x) = embedPoint (F x)
  eq : ∀ z : ℂ, |z.im| < w → P (z,0) = (z+2*π*α,0)
  tube : ∀ z : ℂ, |z.im| < w → ∀ y ∈ closedBall ((z,0):Angles) (2*R),
    DifferentiableAt ℂ P y ∧ DifferentiableAt ℂ (fderiv ℂ P) y ∧
      (fderiv ℂ P y).det = 1 ∧ ‖fderiv ℂ P y‖ ≤ N ∧ ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ J

variable {P : Angles → Angles} {F : Plane → Plane} {α w N J R : ℝ}

theorem CanonicalTube.real (h : CanonicalTube P F α w N J R) {x : Angles} (rx : RealPair x) :
    RealPair (P x) := by
  rw [rx.embed,h.agree]
  simp [RealPair,embedPoint]

theorem CanonicalTube.vertical (h : CanonicalTube P F α w N J R) {x : Angles}
    (rx : RealPair x) (dp : DifferentiableAt ℂ P x) :
    RealPair (fderiv ℂ P x (0,1)) := by
  let g := fun z : ℂ => (x.1,x.2+z)
  have dg : HasDerivAt g (0,1) 0 :=
    (hasDerivAt_const (0:ℂ) x.1).prodMk ((hasDerivAt_id' (0:ℂ)).const_add x.2)
  have e : g 0 = x := by simp [g]
  have d := (dp.hasFDerivAt.comp_hasDerivAt_of_eq 0 dg e.symm)
  have r := real_tangent (X := P ∘ g)
    (fun t => h.real (by simp [g,RealPair,rx.1,rx.2])) 0 (by simpa using d.differentiableAt)
  simpa [d.deriv] using r

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
