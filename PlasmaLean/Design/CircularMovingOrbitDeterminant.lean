/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitModelJacobian

/-! # Smooth graph coefficients in the regularity norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift


namespace Frequency


open GraphMetric BoundedContinuousFunction
open scoped ShapeCoefficient



variable {L V : Set Space} {P Q : AmbientShift}
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {J : Y →L[ℝ] ShapeCoefficient}

namespace MatrixModel
variable (m : MatrixModel L V P Q Y J)
include m


private def ScalarRep (J : Y →L[ℝ] ShapeCoefficient) (f : X → Space → ℝ) :=
  ∃ A : X → Y, ContDiffAt ℝ 1 A 0 ∧
    ∀ u x, J (A u) x = f u x • ContinuousLinearMap.id ℝ Space

variable {f g : X → Space → ℝ}

omit m [CompleteSpace Y] in
private theorem ScalarRep.plus (a : ScalarRep J f) (b : ScalarRep J g) :
    ScalarRep J (fun u x => f u x + g u x) := by
  obtain ⟨A,c,h⟩ := a
  obtain ⟨B,d,e⟩ := b
  refine ⟨fun u => A u + B u,c.add d,fun u x => ?_⟩
  simp only [map_add,add_apply,h,e]
  exact (_root_.add_smul _ _ _).symm

omit m [CompleteSpace Y] in
private theorem ScalarRep.minus (a : ScalarRep J f) (b : ScalarRep J g) :
    ScalarRep J (fun u x => f u x - g u x) := by
  obtain ⟨A,c,h⟩ := a
  obtain ⟨B,d,e⟩ := b
  refine ⟨fun u => A u - B u,c.sub d,fun u x => ?_⟩
  simp only [map_sub,sub_apply,h,e]
  exact (_root_.sub_smul _ _ _).symm

private theorem times (a : ScalarRep J f) (b : ScalarRep J g) :
    ScalarRep J (fun u x => f u x * g u x) := by
  obtain ⟨A,c,h⟩ := a
  obtain ⟨B,d,e⟩ := b
  obtain ⟨T,p⟩ := m.multiply
  refine ⟨fun u => T (A u) (B u),(T.contDiff.contDiffAt.comp _ c).clm_apply d,fun u x => ?_⟩
  rw [p,h,e]
  apply ContinuousLinearMap.ext
  intro y
  simp [smul_smul,mul_comm]

set_option maxHeartbeats 500000 in
/-- The determinant times the identity in the coefficient model. -/
theorem determinant {A : X → Y} (s : ContDiffAt ℝ 1 A 0) :
    ∃ B : X → Y, ContDiffAt ℝ 1 B 0 ∧
      ∀ u x, J (B u) x = (J (A u) x).det • ContinuousLinearMap.id ℝ Space := by
  change ScalarRep J (fun u x => (J (A u) x).det)
  have e (B : Space →L[ℝ] Space) : B.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis B.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : ScalarRep J
      (fun u x => J (A u) x (EuclideanSpace.single j 1) i) := by
    let L := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (E' := Space) Space (EuclideanSpace.single j 1))
    obtain ⟨T,h⟩ := m.linear (L.smulRight (ContinuousLinearMap.id ℝ Space))
    exact ⟨fun u => T (A u),T.contDiff.contDiffAt.comp _ s,fun u x => h _ _⟩
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  repeat' first | apply ScalarRep.minus | apply ScalarRep.plus | apply m.times | exact c _ _
