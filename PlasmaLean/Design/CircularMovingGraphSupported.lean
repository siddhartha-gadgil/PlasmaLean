/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAction
public import PlasmaLean.Design.CircularMovingOrbitAlgebra

/-! # Removing the constant part of an active coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {W : Space → Space} {i : CurvedFace} {e : Plane} {Ω : Set Space}



variable {C S : Set Space} {v : gradientSpace U} {P : Space → Space}


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]




variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


open BoundedContinuousFunction

def constantMatrix : (Space →L[ℝ] Space) →L[ℝ] ShapeCoefficient :=
  let A : (Space →L[ℝ] Space) →ₗ[ℝ] ShapeCoefficient :=
    { toFun := BoundedContinuousFunction.const Space
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  A.mkContinuous 1 (fun x => by rw [one_mul]; exact norm_const_le _)

omit [CompleteSpace E] in
theorem supported_coefficients {P Q : AmbientShift} {V : Set Space}
    (cl : IsCompact L) (cv : IsCompact V) (I : E →L[ℝ] ShapeCoefficient)
    (im : ∀ A, (ActiveField L V P A ∧ ActiveField L V Q A) ↔ ∃ y, I y = A) :
    ∃ R : E →L[ℝ] ShapeCoefficient,
      (∀ a, ActiveField L V P (R a) ∧ ActiveField L V Q (R a)) ∧
      (∀ a x, x ∉ L → R a x = 0) ∧
      ∀ a, (∀ x, x ∉ L → I a x = 0) → R a = I a := by
  obtain ⟨p,hp⟩ := Set.nonempty_compl.mpr cl.ne_univ
  let M := constantMatrix.comp ((evalCLM ℝ p).comp I)
  refine ⟨I - M,?_,?_,?_⟩
  · intro a
    obtain ⟨u,hu⟩ := (im (M a)).mp
      ⟨ActiveField.constant cl cv (I a p),ActiveField.constant cl cv (I a p)⟩
    exact (im _).mpr ⟨a-u,by rw [map_sub,hu,sub_apply]⟩
  · intro a x hx
    obtain ⟨c,e⟩ := ((im _).mpr ⟨a,rfl⟩).1.base.fixed
    change I a x - I a p = 0
    rw [e x hx,e p hp,sub_self]
  intro a ha
  ext x : 1
  change I a x - I a p = I a x
  rw [ha p hp,sub_zero]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
