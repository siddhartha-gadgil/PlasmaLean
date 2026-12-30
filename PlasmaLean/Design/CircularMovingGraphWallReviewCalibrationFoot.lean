/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationCorrection

/-! # High regularity of the actual vacuum traces and normal charts -/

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

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

theorem evaluated_fourteen (A : VectorModes) : ContDiff ℝ 14 (evaluated A) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (f := fun (x : Plane) j => synthesis 18 (A j) x)
  exact contDiff_pi.mpr fun j => synthesis_smooth (s := 18) (m := 14) (by norm_num) _

theorem conormal_smooth (h : RegularMove Ψ) (i : CurvedFace) : ContDiff ℝ 14 (conormal Ψ i) := by
  have cj : ContDiff ℝ 14 (fderiv ℝ Ψ) := h.smooth.fderiv_right (by norm_num)
  have ci : ContDiff ℝ 14 (fun x => (fderiv ℝ Ψ x).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((h.invert x).contDiffAt_map_inverse (n := 14)).comp x cj.contDiffAt
  exact (ContinuousLinearMap.adjoint.contDiff.comp (ci.comp i.ak.contDiff)).clm_apply
    i.normal_analytic.contDiff

theorem normal_smooth (h : RegularMove Ψ) (i : CurvedFace) : ContDiff ℝ 14 (movedNormal Ψ i) :=
  (((conormal_smooth h i).norm ℝ (h.conormal_ne i)).inv fun q =>
    norm_ne_zero_iff.mpr (h.conormal_ne i q)).smul (conormal_smooth h i)

theorem normal_chart (h : RegularMove Ψ) (i : CurvedFace) :
    ContDiff ℝ 14 (Audit.tube Ψ i) :=
  (((h.smooth.of_le (by norm_num : (14 : ℕ∞ω) ≤ 15)).comp i.ak.contDiff).comp contDiff_snd).add
    (contDiff_fst.smul ((normal_smooth h i).comp contDiff_snd))

theorem chart_inverse (h : RegularMove Ψ) (i : CurvedFace) (p : Plane) :
    (∃ U ∈ 𝓝 (0,p), InjOn (Audit.tube Ψ i) U) ∧
    ∃ T : Space → BoxPoint, ContDiffAt ℝ 14 T (movedPoint Ψ i p) ∧
      T (movedPoint Ψ i p) = (0,p) ∧
      ∀ᶠ y in 𝓝 (movedPoint Ψ i p), Audit.tube Ψ i (T y) = y := by
  let A := (fderiv ℝ (Audit.tube Ψ i) (0,p)).toLinearMap
  have inj : Function.Injective A := tube_immersion h i p
  have sur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank cartEquiv.toLinearEquiv.finrank_eq).mp inj
  let L := (LinearEquiv.ofBijective A ⟨inj,sur⟩).toContinuousLinearEquiv
  have c : ContDiffAt ℝ 14 (Audit.tube Ψ i) (0,p) := (normal_chart h i).contDiffAt
  have d : HasFDerivAt (Audit.tube Ψ i) (L : BoxPoint →L[ℝ] Space) (0,p) :=
    (c.differentiableAt (by norm_num)).hasFDerivAt
  have s := c.hasStrictFDerivAt d (by norm_num)
  let e := s.toOpenPartialHomeomorph (Audit.tube Ψ i)
  rw [← tube_zero]
  exact ⟨⟨e.source, e.open_source.mem_nhds s.mem_toOpenPartialHomeomorph_source, e.injOn⟩,
    e.symm,c.to_localInverse d (by norm_num), s.localInverse_apply_image,
    s.eventually_right_inverse⟩

theorem closed_two (a : ContDiffAt ℝ 1 B x)
    (c : ∀ᶠ z in 𝓝 x, fieldCurl B z = 0)
    (h : ContDiffAt ℝ 3 (fieldDiv B) x) : ContDiffAt ℝ 2 B x := by
  have test : ClosedTest {x} B := by
    obtain ⟨U,v,o,m⟩ := _root_.mem_nhds_iff.mp ((a.eventually (by simp)).and c)
    exact ⟨U,o,singleton_subset_iff.mpr m,
      fun y hy => (v hy).1.contDiffWithinAt,fun y hy => (v hy).2⟩
  obtain ⟨f,e⟩ := test.local_form x (mem_singleton _)
  have d : ContDiffAt ℝ 2 f x := by
    rw [show (2 : ℕ∞ω) = ↑(1:ℕ) + 1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun z => innerSL ℝ (B z),⟨_,e,?_⟩,?_⟩
    · intro z hz
      have y : fderiv ℝ f z = innerSL ℝ (B z) := ContinuousLinearMap.ext fun v => (hz v).1
      dsimp only
      rw [← y]
      exact (hz 0).2.hasFDerivAt
    simpa [Function.comp_def] using (innerSL ℝ (E := Space)).contDiff.contDiffAt.comp x a
  have q : gradient f =ᶠ[𝓝 x] B := by
    filter_upwards [e] with z hz
    exact ext_inner_right ℝ fun v => inner_gradient_left.trans (hz v).1
  have g : GraphJet.lap f =ᶠ[𝓝 x] fieldDiv B := by
    filter_upwards [q.eventually_nhds] with y hy
    rw [GraphJet.lap,fieldDiv,fieldDiv,(show gradient f =ᶠ[𝓝 y] B from hy).fderiv_eq]
  have l := poisson_step (n := 2) le_rfl d (h.congr_of_eventuallyEq g)
  have j : ContDiffAt ℝ 2 (gradient f) x :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (l.fderiv_right (by norm_num))
  exact j.congr_of_eventuallyEq q.symm

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
