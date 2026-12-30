/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationBodyOpen

/-! # Continuous heights have null graphs even without differentiability -/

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

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

theorem graph_null (h : RegularMove Ψ) (c : Continuous g) (i : CurvedFace) :
    volume (graph Ψ i g) = 0 := by
  let A := {p : BoxPoint | p.1 = g p.2}
  have m : MeasurableSet A := measurableSet_eq_fun measurable_fst
    (c.measurable.comp measurable_snd)
  have n : volume A = 0 := by
    rw [Measure.volume_eq_prod ℝ Plane,Measure.prod_apply_symm m]
    have e (q : Plane) : (fun x => (x,q)) ⁻¹' A = {g q} := rfl
    simp only [e,measure_singleton,lintegral_zero]
  have emb : MeasurableEmbedding cartEquiv :=
    cartEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have : (volume : Measure BoxPoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ Plane,Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have d : DifferentiableOn ℝ (cartEquiv.symm ∘ line Ψ i) A :=
    (cartEquiv.symm.differentiable.comp ((line_smooth h i).differentiable
      (by norm_num))).differentiableOn
  have v := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d n
  rw [← cart_preserves.map_eq,emb.map_apply]
  refine measure_mono_null ?_ v
  rintro x ⟨p,hp⟩
  exact ⟨(g p,p),rfl,by simp [Function.comp_apply,hp]⟩

theorem graph_ae (h : RegularMove Ψ) (c : Continuous g) (i : CurvedFace) :
    ∀ᵐ x ∂volume, x ∉ graph Ψ i g := by
  simpa [ae_iff] using graph_null h c i

theorem body_ae (a : Solid Ψ i P) (c : Small b g) :
    closure (body P b g) =ᵐ[volume] body P b g := by
  filter_upwards [graph_ae a.reg c.cont i] with x hx
  refine ⟨fun y => by_contra fun z => hx (frontier_subset a c ?_),fun t => subset_closure t⟩
  exact ⟨y,fun t => z (interior_subset t)⟩

theorem solid_ae (a : Solid Ψ i P) : closure P =ᵐ[volume] P := by
  filter_upwards [graph_ae a.reg (continuous_const (y := (0:ℝ))) i] with x hx
  refine ⟨fun y => ?_,fun t => subset_closure t⟩
  rw [a.cl] at y
  exact y.resolve_right (by rintro ⟨p,rfl⟩; exact hx ⟨p,zero Ψ i p⟩)

theorem band_ae (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) :
    ∀ᵐ y ∂volume, y ∈ b.band →
      ∃ p ∈ angularOpen, ∃ r : ℝ, |r| < b.width ∧ line Ψ i (r,p) = y := by
  let F := fun z : BoxPoint => line Ψ i (z.1-b.width,z.2)
  have c : ContDiff ℝ 1 F := ((line_smooth h i).of_le (by norm_num)).comp
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  filter_upwards [seam_null (P := F) (h := 2*b.width) (fun _ _ => c.contDiffAt)] with y ey
  intro a
  obtain ⟨⟨r,p⟩,⟨t,hp⟩,e⟩ := cell _ a
  change r ∈ Icc (-b.width) b.width at t
  have hit : y ∈ F '' cutBox (2*b.width) := by
    refine ⟨(r+b.width,p),⟨⟨?_,?_⟩,hp⟩,?_⟩
    · change 0 ≤ r+b.width
      linarith [t.1]
    · change r+b.width ≤ 2*b.width
      linarith [t.2]
    · simpa [F] using e
  obtain ⟨⟨s,q⟩,⟨a,k⟩,z⟩ := (show y ∈ F '' openCell (2*b.width) from ey.mp hit)
  change s ∈ Ioo 0 (2*b.width) at a
  exact ⟨q,k,s-b.width,abs_lt.mpr ⟨by linarith [a.1],by linarith [a.2]⟩,z⟩

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
