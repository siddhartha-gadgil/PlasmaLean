/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitAlgebra

/-! # Operator bounds in the simultaneous angular coefficient class -/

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

abbrev EndSpace := Space →L[ℝ] Space

/-- A common Banach model for the coefficient space in two translation directions. -/
structure MatrixModel (L V : Set Space) (P Q : AmbientShift) (Y : Type)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (J : Y →L[ℝ] ShapeCoefficient) : Prop where
  compact : IsCompact L
  regular : IsCompact V
  inj : Function.Injective J
  range : ∀ A, (ActiveField L V P A ∧ ActiveField L V Q A) ↔ ∃ y, J y = A

variable {L V : Set Space} {P Q : AmbientShift}
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {J : Y →L[ℝ] ShapeCoefficient}

/-- Existence needs no numerical bounds on the individual regularity tests. -/
theorem matrix_model (cp : IsCompact L) (cv : IsCompact V) (P Q : AmbientShift) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (J : Y →L[ℝ] ShapeCoefficient), MatrixModel L V P Q Y J := by
  obtain ⟨W,_,_,_,I,j,e⟩ := (active_presented (E := EndSpace) cp V P).inter
    (active_presented cp V Q)
  exact ⟨W,inferInstance,inferInstance,inferInstance,I,cp,cv,j,e⟩

namespace MatrixModel
variable (m : MatrixModel L V P Q Y J)
include m

omit [CompleteSpace Y] in
theorem active (y : Y) : ActiveField L V P (J y) ∧ ActiveField L V Q (J y) :=
  (m.range _).mpr ⟨y,rfl⟩

omit [CompleteSpace Y] in
theorem unit : ∃ y : Y, J y = unitMatrix :=
  (m.range _).mp ⟨ActiveField.constant m.compact m.regular _,
    ActiveField.constant m.compact m.regular _⟩

theorem linear (M : EndSpace →L[ℝ] EndSpace) :
    ∃ T : Y →L[ℝ] Y, ∀ y x, J (T y) x = M (J y x) := by
  obtain ⟨T,h⟩ := Presented.lift J m.inj ((M.compLeftContinuousBounded Space).comp J)
    (fun y => (m.range _).mp
      ⟨(m.active y).1.linear m.compact m.regular M (fun _ => rfl),
        (m.active y).2.linear m.compact m.regular M (fun _ => rfl)⟩)
  exact ⟨T,fun y x => DFunLike.congr_fun (h y) x⟩

omit m [CompleteSpace Y] in
private theorem mul_clm : ∃ T : ShapeCoefficient →L[ℝ] ShapeCoefficient →L[ℝ] ShapeCoefficient,
    ∀ A B x, T A B x = (A x).comp (B x) := by
  let F := LinearMap.mk₂ ℝ (fun A B : ShapeCoefficient => A * B)
    (fun A B C => by ext x y; rfl) (fun r A B => by
      apply BoundedContinuousFunction.ext
      intro x
      apply ContinuousLinearMap.ext
      intro y
      change r • A x (B x y) = r • A x (B x y)
      rfl) (fun A B C => by apply BoundedContinuousFunction.ext; intro x; apply ContinuousLinearMap.ext; intro y; exact map_add (A x) (B x y) (C x y)) (fun r A B => by
      apply BoundedContinuousFunction.ext
      intro x
      apply ContinuousLinearMap.ext
      intro y
      exact map_smul (A x) r (B x y))
  have b (A B : ShapeCoefficient) : ‖F A B‖ ≤ 1 * ‖A‖ * ‖B‖ := by
    rw [one_mul]
    exact norm_mul_le A B
  exact ⟨F.mkContinuous₂ 1 b,fun _ _ _ => rfl⟩

theorem multiply :
    ∃ T : Y →L[ℝ] Y →L[ℝ] Y, ∀ y z x, J (T y z) x = (J y x).comp (J z x) := by
  obtain ⟨op,h⟩ := mul_clm
  let B := ((ContinuousLinearMap.compL ℝ Y ShapeCoefficient ShapeCoefficient).flip J).comp
    (op.comp J)
  let M := ContinuousLinearMap.compL ℝ Space Space Space
  obtain ⟨T,e⟩ := Presented.bilinear J m.inj B (fun y z => (m.range _).mp
    ⟨(m.active y).1.bilinear m.compact M (m.active z).1 (h _ _),
      (m.active y).2.bilinear m.compact M (m.active z).2 (h _ _)⟩)
  exact ⟨T,fun y z x => (DFunLike.congr_fun (e y z) x).trans (h _ _ _)⟩
