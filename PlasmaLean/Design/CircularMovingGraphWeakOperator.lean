/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitResponseOperator
public import PlasmaLean.Design.CircularMovingGraphAction

/-! # A common neighborhood for the weak incident solution operator -/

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

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {E G Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

omit [CompleteSpace G] in
private theorem operator_load (cp : IsCompact L) (F : G → Space → Space)
    (m : ∀ w, MemLp (F w) 2 (volume.restrict (U ∩ L)))
    (H : G →L[ℝ] ShellL2 U)
    (rep : ∀ w, H w = (graphLoad_mem cp (m w)).toLp (L.indicator (F w))) :
    ∃ R : ShapeCoefficient →L[ℝ] G →L[ℝ] gradientSpace U,
      ∀ a w, R a w = graphLoad cp (m w) a := by
  let R := (ContinuousLinearMap.compL ℝ G (ShellL2 U) (gradientSpace U)
    (gradientSpace U).orthogonalProjectionOnto).comp
      (((ContinuousLinearMap.compL ℝ G (ShellL2 U) (ShellL2 U)).flip H).comp (multiplier U))
  have e (a : ShapeCoefficient) (w : G) : R a w = graphLoad cp (m w) a := by
    change (gradientSpace U).orthogonalProjectionOnto (multiplier U a (H w)) = _
    rw [rep]
    rfl
  exact ⟨R,e⟩

omit [CompleteSpace G] [CompleteSpace E] [CompleteSpace Z] in
private theorem weak_response_transfer (cp : IsCompact L) (F : G → Space → Space)
    (m : ∀ w, MemLp (F w) 2 (volume.restrict (U ∩ L)))
    (R : ShapeCoefficient →L[ℝ] G →L[ℝ] gradientSpace U)
    (e : ∀ a w, R a w = graphLoad cp (m w) a)
    (I : E →L[ℝ] ShapeCoefficient) (J : Z →L[ℝ] gradientSpace U)
    (v : X → G →L[ℝ] Z)
    (off : ∀ a y, y ∉ L → I a y = 0)
    (A : X → E)
    (eq : ∀ᶠ t in 𝓝 (0 : X), ∀ y,
      I (A t) y = ContinuousLinearMap.id ℝ Space - metric D t y)
    (sol : ∀ᶠ p in 𝓝 (0:X), ∀ w u,
      u = R (I (A p)) w + matrixMap U (I (A p)) u ↔ u = J (v p w)) :
    ∀ᶠ p in 𝓝 (0:X), ∀ w u, WeakCorrection D U (F w) p u ↔ u = J (v p w) := by
  filter_upwards [sol,eq] with p hp ep w u
  have h := hp w u
  rw [e (I (A p)) w] at h
  exact (weak_fixed D cp (m w) (off (A p)) ep u).trans h

theorem weak_response_operator (cp : IsCompact L) (F : G → Space → Space)
    (m : ∀ w, MemLp (F w) 2 (volume.restrict (U ∩ L)))
    (H : G →L[ℝ] ShellL2 U)
    (rep : ∀ w, H w = (graphLoad_mem cp (m w)).toLp (L.indicator (F w)))
    (I : E →L[ℝ] ShapeCoefficient) (J : Z →L[ℝ] gradientSpace U)
    (inj : Function.Injective J)
    (mult : ∀ a z, ∃ y, J y = matrix U (I a) (J z))
    (load : ∀ a w, ∃ y, J y = graphLoad cp (m w) (I a))
    (off : ∀ a y, y ∉ L → I a y = 0)
    (A : X → E) (ca : ContDiffAt ℝ 1 A 0) (az : A 0 = 0)
    (eq : ∀ᶠ t in 𝓝 (0 : X), ∀ y,
      I (A t) y = ContinuousLinearMap.id ℝ Space - metric D t y) :
    ∃ v : X → G →L[ℝ] Z, ContDiffAt ℝ 1 v 0 ∧ v 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0:X), ∀ w u, WeakCorrection D U (F w) p u ↔ u = J (v p w) := by
  obtain ⟨R,e⟩ := operator_load cp F m H rep
  have act : ∀ a z, ∃ y, J y = matrixMap U (I a) (J z) := by
    intro a z
    rw [matrixMap_eq]
    exact mult a z
  have data : ∀ a w, ∃ y, J y = R (I a) w := by
    intro a w
    rw [e (I a) w]
    exact load a w
  obtain ⟨v,cv,zv,sol⟩ := Presented.response_operator I J inj (matrixMap U) R act data A ca az
  exact ⟨v,cv,zv,weak_response_transfer D cp F m R e I J v off A eq sol⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
