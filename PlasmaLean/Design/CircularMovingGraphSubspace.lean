/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRegularResponse

/-! # Solving the graph equation on a regular subspace -/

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



def sandwich {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : E →L[ℝ] F) (p : F →L[ℝ] E) :
    (F →L[ℝ] F) →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E F E p).comp ((ContinuousLinearMap.compL ℝ E F F).flip i)

def matrixMap (U : Set Space) : ShapeCoefficient →L[ℝ] gradientSpace U →L[ℝ] gradientSpace U :=
  (sandwich (gradientSpace U).subtypeL (gradientSpace U).orthogonalProjectionOnto).comp
    (multiplier U)

theorem matrixMap_eq (A : ShapeCoefficient) (u : gradientSpace U) :
    matrixMap U A u = matrix U A u := rfl

theorem weak_fixed (cp : IsCompact L) (m : MemLp B 2 (volume.restrict (U ∩ L)))
    {A : ShapeCoefficient} (off : ∀ x, x ∉ L → A x = 0)
    {t : X} (eq : ∀ x, A x = ContinuousLinearMap.id ℝ Space - metric D t x)
    (u : gradientSpace U) :
    WeakCorrection D U B t u ↔ u = graphLoad cp m A + matrixMap U A u := by
  have key (w : gradientSpace U) :
      ⟪u - matrixMap U A u,w⟫ = ∫ y in U, ⟪metric D t y (u.val y),w.val y⟫ := by
    rw [inner_sub_left,matrixMap_eq]
    change ⟪u.val,w.val⟫ - ⟪(gradientSpace U).orthogonalProjectionOnto
      (multiplier U A u.val),w⟫ = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,L2.inner_def,L2.inner_def,
      ← integral_sub (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
    apply integral_congr_ae
    filter_upwards [multiplier_apply A u.val] with y hy
    rw [hy,eq,sub_apply,ContinuousLinearMap.id_apply,inner_sub_left,sub_sub_cancel]
  have rhs (w : gradientSpace U) : ⟪graphLoad cp m A,w⟫ =
      ∫ y in U, ⟪B y - metric D t y (B y),w.val y⟫ := by
    rw [graphLoad_pair cp m A off]
    simp only [eq,sub_apply,ContinuousLinearMap.id_apply]
  rw [← sub_eq_iff_eq_add]
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro w
    rw [key,rhs,h w]
  intro h w
  exact (key w).symm.trans ((congrArg (fun x => ⟪x,w⟫) h).trans (rhs w))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
