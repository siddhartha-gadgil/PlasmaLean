/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackFlat
public import PlasmaLean.Design.CircularStackPeriods

/-! # The outer row and the Neumann condition determine the full trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Forms Vacuum

abbrev AnglePoint := ℝ × ℝ

/-- Boundary data of the middle potential on the outer face.
The vanishing normal derivative is expressed by membership in the tangent plane. -/
structure FaceData (S : AnglePoint → Space) (B : Space → Space) (ν : ℝ)
    (φ : AnglePoint → ℝ) : Prop where
  smooth : Differentiable ℝ φ
  first : ∀ x y, φ (x+2*π,y) = φ (x,y)
  second : ∀ x y, φ (x,y+2*π) = φ (x,y)
  trace : ∀ p w, fderiv ℝ φ p w = inner ℝ (B (S p)) (fderiv ℝ S p w)
  tangent : ∀ p, ∃ w, fderiv ℝ S p w = B (S p)
  row : ∀ p, inner ℝ (B (S p)) (fderiv ℝ S p (ν,1)) = 0

theorem FaceData.zero {S : AnglePoint → Space} {B : Space → Space} {ν : ℝ}
    {φ : AnglePoint → ℝ} (d : FaceData S B ν φ) (irr : Irrational ν) :
    ∀ p, B (S p) = 0 := by
  have h := irrational_constant irr d.smooth d.first d.second
    (fun p => (d.trace p _).trans (d.row p))
  intro p
  obtain ⟨w,hw⟩ := d.tangent p
  have e := d.trace p w
  have z : fderiv ℝ φ p = 0 := by
    exact ((hasFDerivAt_const (φ 0) p).congr_of_eventuallyEq
      (Eventually.of_forall h)).fderiv
  rw [z,hw,zero_apply] at e
  exact inner_self_eq_zero.mp e.symm

theorem rank_at_face {S : AnglePoint → Space} {B : Space → Space}
    (ds : Differentiable ℝ S) (imm : ∀ p, Function.Injective (fderiv ℝ S p))
    (z : ∀ p, B (S p) = 0) (p : AnglePoint) (db : DifferentiableAt ℝ B (S p))
    (eq : divOp (fderiv ℝ B (S p)) = 0 ∧ curlOp (fderiv ℝ B (S p)) = 0) :
    fderiv ℝ B (S p) = 0 := by
  have d := db.hasFDerivAt.comp p (ds p).hasFDerivAt
  have e := d.unique ((hasFDerivAt_const (0 : Space) p).congr_of_eventuallyEq
    (Eventually.of_forall z))
  exact rank_zero _ _ (imm p) (fun v => DFunLike.congr_fun e v) eq.1 eq.2

end PlasmaLean.Circular.CoilControl
