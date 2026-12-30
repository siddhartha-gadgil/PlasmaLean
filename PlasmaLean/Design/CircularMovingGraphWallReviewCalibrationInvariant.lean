/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationCore

/-! # The homotopy pairing for all three cells, including an open magnetic wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {D W : Set Space} {A B V X : Space → Space} {Φ : Space ≃ₜ Space}
    {η h γ p : ℝ} {n : Space → ℝ}

open MaterialPath

theorem invariant (s : Side D B) (no : Local D W B)
    (cv : ContDiff ℝ 2 V) (sv : tsupport V ⊆ W)
    (ex : Extension D B A)
    (z : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, fieldCurl A (homotopy V (t,x)) = 0) :
    (∫ x in D, work (homotopy V) A A (1,x)) =
      ∫ x in D, work (homotopy V) A A (0,x) := by
  let P := homotopy V
  let L := A
  let X := A
  have c := homotopy_smooth cv
  have a := ex.smooth.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have b := a
  have same : EqOn X B D := ex.same.mono subset_closure
  let F := fun t x => work P L X (t,x)
  let G := fun t x => fderiv ℝ (work P L X) (t,x) (1,0)
  obtain ⟨cw,cp⟩ := work_reg c a b
  have g : Continuous (Function.uncurry G) :=
    (cw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) s.cp.measure_lt_top⟩
  have i : Continuous (F 0) := cw.continuous.comp (continuous_const.prodMk continuous_id)
  have supp : ∀ᵐ x ∂volume.restrict D, x ∈ closure D :=
    (ae_restrict_mem s.md).mono fun _ hx => subset_closure hx
  refine (Persist.weak_transport (F := F) (G := G) s.cp supp g.continuousOn ?_ ?_
    (side_int s i.continuousOn)).2
  · intro x _ t _
    exact ((cw.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
  intro t ht
  have cf : ContDiff ℝ 1 (fun y => MaterialPath.potential P L (t,y)) :=
    cp.comp (contDiff_const.prodMk contDiff_id)
  refine (setIntegral_congr_fun s.md ?_).trans (no _ cf (supported cv sv _ _))
  intro x hx
  exact (spatial_rate c a b t x (z t ht x hx)).trans (congrArg (fderiv ℝ (fun y => MaterialPath.potential P L (t,y)) x) (same hx))

theorem stationary (s : Side D B) (no : Local D W B)
    (w : Chart W V Φ) (cv : ContDiff ℝ 2 V) (sv : tsupport V ⊆ W)
    (ex : Extension D B A)
    (z : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, fieldCurl A (homotopy V (t,x)) = 0) :
    (∫ x in D, ⟪B x,covector Φ A x⟫) = Load.energy D B := by
  have a := invariant s no cv sv ex z
  rw [← Endpoint.slice (homotopy_smooth cv),← Endpoint.slice (homotopy_smooth cv)] at a
  have e : (fun x => homotopy V (1,x)) = ⇑Φ := by funext x; simp [homotopy,w.chart]
  have d : (fun x => homotopy V (0,x)) = id := by funext x; simp [homotopy]
  rw [e,d] at a
  refine Eq.trans ?_ (a.trans ?_)
  · apply setIntegral_congr_fun s.md
    intro x hx
    change ⟪B x, GraphMetric.covector Φ A x⟫ = ⟪A (Φ x),fderiv ℝ Φ x (A x)⟫
    rw [GraphMetric.covector,ContinuousLinearMap.adjoint_inner_right,ex.same (subset_closure hx),
      real_inner_comm]
  apply setIntegral_congr_fun s.md
  intro x hx
  simp [ex.same (subset_closure hx)]

/-- The fixed magnetic pairing is valid even when the increment is merely
square-integrable. All uses of closedness outside the reference cell are
confined to the straight homotopy and its endpoint. -/
theorem fixedpair (s : Side D B) (no : Local D W B) (w : Chart W V Φ)
    (cv : ContDiff ℝ 2 V) (sv : tsupport V ⊆ W) (ex : Extension D B A)
    (z : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, fieldCurl A (homotopy V (t,x)) = 0)
    (t : ClosedTest (closure (Φ '' D)) A) (x : NullFlux D X) :
    (∫ y in Φ '' D, ⟪pushField Φ (B+X) y,A y⟫) = Load.energy D B := by
  rw [push_pair s.md (w.smooth.of_le (by norm_num)) (w.backward.of_le (by norm_num))]
  rw [← Φ.image_closure] at t
  have test : ClosedTest (closure D) (covector Φ A) := t.pull w.smooth
  have m := (test.mem s.cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  change (∫ y in D, ⟪(B+X) y,covector Φ A y⟫) = _
  simp only [Pi.add_apply,inner_add_left]
  rw [integral_add (pair_int (side_mem s) m) (pair_int x.mem m),x.test _ test,add_zero]
  exact stationary s no w cv sv ex z

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
