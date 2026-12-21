/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixRealLift
public import PlasmaLean.Design.CircularModeIdentity

/-! # Continuation of a real translation between two section curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open RotationSeries PlasmaLean.Circular.CoilControl.Newton

theorem translate_unique {Y Z : ℂ → Angles} {b v : ℝ}
    (ry : ∀ t : ℝ, RealPair (Y t)) (rz : ∀ t : ℝ, RealPair (Z t))
    (dy : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Y z)
    (dz : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Z z)
    (eq : ∀ t : ℝ, traceReal Y t = traceReal Z (t+v)) :
    ∀ z : ℂ, |z.im| < b → Y z = Z (z+v) := by
  let W := fun z : ℂ => Z (z+v)
  have dw (z : ℂ) (hz : |z.im| < b) : DifferentiableAt ℂ W z :=
    (dz (z+v) (by simpa using hz)).comp z (differentiableAt_id.add_const _)
  have real (t : ℝ) : Y t = W t := by
    unfold W
    rw [← Complex.ofReal_add]
    exact (ry t).embed.trans ((congrArg embedPoint (eq t)).trans (rz (t+v)).embed.symm)
  intro z hz
  exact Prod.ext
    (line_identity (f := fun u => (Y u).1) (g := fun u => (W u).1)
      (fun u hu => (dy u hu).fst) (fun u hu => (dw u hu).fst)
      (fun t => congrArg Prod.fst (real t)) hz)
    (line_identity (f := fun u => (Y u).2) (g := fun u => (W u).2)
      (fun u hu => (dy u hu).snd) (fun u hu => (dw u hu).snd)
      (fun t => congrArg Prod.snd (real t)) hz)

end PlasmaLean.Circular.Construction.Flow.Persist
