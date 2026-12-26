/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascade

/-! # Translated angular derivatives of triangular loads -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric


variable {U K V : Set Space} {P Q : AmbientShift} {v w z : gradientSpace U} {n : ℕ}
    {A : ShapeCoefficient}

open GraphMetric


theorem MatrixData.derivative {M : ℝ → ShapeCoefficient} (cm : ContDiff ℝ (↑n+1) M)
    {K : Set Space} (ck : IsCompact K) (off : ∀ t x, x ∉ K → M t x = M 0 x)
    {H : ℝ → Space → Space →L[ℝ] Space}
    (ch : ContDiff ℝ (↑n+1) (Function.uncurry H)) (eq : ∀ t x, M t x = H t x) :
    MatrixData n (deriv M 0) := by
  have dm := (cm.differentiable (by simp) 0).hasDerivAt
  have pt (x : Space) : deriv M 0 x = fderiv ℝ (Function.uncurry H) (0,x) (1,0) := by
    let ev : ShapeCoefficient →L[ℝ] (Space →L[ℝ] Space) := BoundedContinuousFunction.evalCLM ℝ x
    have a := ev.hasFDerivAt.comp_hasDerivAt (0:ℝ) dm
    have b := (ch.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))
    change HasDerivAt (fun t => M t x) (deriv M 0 x) 0 at a
    simp_rw [eq] at a
    exact a.unique b
  refine ⟨?_,K,ck,0,?_⟩
  · rw [show ⇑(deriv M 0) = _ from funext pt]
    exact ((ch.fderiv_right le_rfl).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  intro x hx
  let ev : ShapeCoefficient →L[ℝ] (Space →L[ℝ] Space) := BoundedContinuousFunction.evalCLM ℝ x
  have a := ev.hasFDerivAt.comp_hasDerivAt (0:ℝ) dm
  change HasDerivAt (fun t => M t x) (deriv M 0 x) 0 at a
  exact a.unique ((hasDerivAt_const (0:ℝ) (M 0 x)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => off t x hx))

variable {f g : gradientSpace U} (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)

include mu inv

omit mu inv in
theorem compression_rate {M : ℝ → ShapeCoefficient} (sm : ContDiff ℝ (↑n+1) M) (U : Set Space) :
    HasDerivAt (GraphMetric.compress U M) (matrix U (deriv M 0)) 0 := by
  let R := (gradientSpace U).orthogonalProjectionOnto
  let S := (gradientSpace U).subtypeL
  have d := (multiplier U).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((sm.differentiable (by simp) 0).hasDerivAt)
  have h := (hasDerivAt_const (0:ℝ) R).clm_comp (d.clm_comp (hasDerivAt_const (0:ℝ) S))
  simp only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,zero_add,add_zero] at h
  exact h

theorem MatrixData.operator_rate (c : MatrixData (n+1) A) :
    ∃ B : ShapeCoefficient, MatrixData n B ∧
      HasDerivAt (P.translatedOperator (matrix U A)) (matrix U B) 0 := by
  obtain ⟨M,K,ck,sm,eq,off⟩ := c.translate P
  have ch := P.shiftMatrix_regular c.smooth
  rw [Nat.cast_succ] at sm ch
  have data := MatrixData.derivative (n := n) (M := M) (H := P.shiftMatrix A) sm ck off ch eq
  have hr := compression_rate (M := M) (n := n) sm U
  rw [← translated_matrix (A := A) (M := M) mu inv eq] at hr
  exact ⟨deriv M 0,data,hr⟩

variable (ca : MatrixData n A) (ia : (matrix U A).IsInvertible)
include ca ia

theorem Cascade.load_regular (h : Cascade A n f) :
    ContDiff ℝ n (P.translatedLoad f) := by
  induction h with
  | source f F c k e => exact P.translatedLoad_regular mu inv e c k
  | add f g _ _ a b =>
    have eq : P.translatedLoad (f+g) = P.translatedLoad f + P.translatedLoad g := by
      funext t
      simp [translatedLoad]
    rw [eq]
    exact a.add b
  | sub f g _ _ a b =>
    have eq : P.translatedLoad (f-g) = P.translatedLoad f - P.translatedLoad g := by
      funext t
      simp [translatedLoad]
    rw [eq]
    exact a.sub b
  | step B w c _ ih =>
    have cw : ContDiff ℝ n (fun t => P.pullGradient U t w) :=
      P.orbit_regular mu inv (P.pullGradient_regular mu inv rfl ia
        (ca.operator mu inv).contDiffAt ih.contDiffAt)
    rw [show P.translatedLoad (matrix U B w) = _ from
      (funext (P.translated_equation mu inv (A := matrix U B) (v := w) rfl)).symm]
    exact (c.operator mu inv).clm_apply cw

theorem Cascade.orbit (h : Cascade A n (matrix U A v)) :
    ContDiff ℝ n (fun t => P.pullGradient U t v) :=
  P.orbit_regular mu inv (P.pullGradient_regular mu inv rfl ia
    (ca.operator mu inv).contDiffAt (h.load_regular mu inv ca ia).contDiffAt)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
