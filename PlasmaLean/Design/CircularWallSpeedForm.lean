/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockForm
public import PlasmaLean.Design.CircularWallFaceExtension
public import PlasmaLean.Design.CircularWallSmallAction

/-! # A closed form detecting the angular speed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.speed_form (i : CurvedFace) : i.Detects (fun q => (i.speed q : ℂ)) := by
  obtain ⟨f,cf,hf⟩ := i.face_extension (u := fun p => cos p.2) (by fun_prop)
    (i.descends (fun _ _ => rfl) (fun _ y => cos_add_two_pi y))
  obtain ⟨g,cg,hg⟩ := i.face_extension (u := fun p => sin p.2) (by fun_prop)
    (i.descends (fun _ _ => rfl) (fun _ y => sin_add_two_pi y))
  obtain ⟨F,cl,pair⟩ := i.clock_form cf cg hf hg
  refine ⟨F,fun _ => 0,cl,⟨univ,isOpen_univ,subset_univ _,contDiffOn_const,?_⟩,?_⟩
  · intro x _
    simp [curlOp]
  intro q
  rw [← i.vel q,pair]
  simp

end PlasmaLean.Circular.Construction.Flow.Persist
