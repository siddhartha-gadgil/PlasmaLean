/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitDeterminant
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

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


variable [CompleteSpace X]
  (D : X →ₗ[ℝ] (Space → Space))

/-- The metric depends differentiably in the simultaneous angular model. -/
theorem metric_family (sm : ContDiff ℝ 15 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (away : ∀ u x, x ∈ V → ContDiffAt ℝ ∞ (D u) x)
    (ep : ∀ u, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*18+1) *
      motionEnergy (shiftedMotion P (D u) 19 j)))
    (eq : ∀ u, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*18+1) *
      motionEnergy (shiftedMotion Q (D u) 19 j))) :
    ∃ B : X → Y, ContDiffAt ℝ 1 B 0 ∧
      ∀ᶠ u in 𝓝 (0:X), ∀ x, J (B u) x = GraphMetric.metric D u x := by
  obtain ⟨A,c,h⟩ := m.jacobian D sm fix away ep eq
  obtain ⟨T,p⟩ := m.multiply
  obtain ⟨a,e⟩ := m.unit
  have z : T (A 0) = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    apply m.inj
    apply BoundedContinuousFunction.ext
    intro x
    rw [p,h,jac_zero]
    rfl
  have i : (T (A 0)).IsInvertible := by
    rw [z]; exact ⟨ContinuousLinearEquiv.refl ℝ Y,rfl⟩
  let B (u : X) := (T (A u)).inverse a
  have t : ContDiffAt ℝ 1 (fun u => T (A u)) 0 := T.contDiff.contDiffAt.comp _ c
  have b : ContDiffAt ℝ 1 B 0 := (t.clm_inverse i).clm_apply contDiffAt_const
  let adj : EndSpace →L[ℝ] EndSpace :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨R,r⟩ := m.linear adj
  obtain ⟨E,d,v⟩ := m.determinant c
  refine ⟨fun u => T (E u) (T (B u) (R (B u))),
    (T.contDiff.contDiffAt.comp _ d).clm_apply
      ((T.contDiff.contDiffAt.comp _ b).clm_apply (R.contDiff.contDiffAt.comp _ b)),?_⟩
  filter_upwards [t.continuousAt.eventually i.eventually_nhds,
    graph_orientation D m.compact (sm.of_le (by norm_num)) fix] with u iu ou x
  have g : J (B u) x = (GraphMetric.jac D u x).inverse := by
    have g : (GraphMetric.jac D u x).comp (J (B u) x) = ContinuousLinearMap.id ℝ Space := by
      rw [← h,← p,show T (A u) (B u) = a from iu.self_apply_inverse a,e]
      rfl
    apply ContinuousLinearMap.ext
    intro y
    apply (ou x).1.injective
    rw [(ou x).1.self_apply_inverse]
    exact DFunLike.congr_fun g y
  rw [p,p,r,v,h,g,GraphMetric.metric,abs_of_pos (ou x).2]
  rfl

/-- The metric perturbation lifted into the model, with exact base value. -/
theorem metric_difference (sm : ContDiff ℝ 15 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (away : ∀ u x, x ∈ V → ContDiffAt ℝ ∞ (D u) x)
    (ep : ∀ u, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*18+1) *
      motionEnergy (shiftedMotion P (D u) 19 j)))
    (eq : ∀ u, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*18+1) *
      motionEnergy (shiftedMotion Q (D u) 19 j))) :
    ∃ A : X → Y, ContDiffAt ℝ 1 A 0 ∧ A 0 = 0 ∧
      ∀ᶠ u in 𝓝 (0:X), ∀ x,
        J (A u) x = ContinuousLinearMap.id ℝ Space - GraphMetric.metric D u x := by
  obtain ⟨B,c,h⟩ := m.metric_family D sm fix away ep eq
  obtain ⟨a,e⟩ := m.unit
  refine ⟨fun u => a - B u,contDiffAt_const.sub c,?_,?_⟩
  · apply sub_eq_zero.mpr
    apply m.inj
    rw [e]
    apply BoundedContinuousFunction.ext
    intro x
    rw [h.self_of_nhds x,GraphMetric.metric_zero]
    rfl
  · filter_upwards [h] with u hu x
    rw [map_sub,sub_apply,hu,e]
    rfl

end MatrixModel
end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
