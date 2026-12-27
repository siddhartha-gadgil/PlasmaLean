/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallPotential

/-! # Flux limits for the magnetic energy variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

theorem flux_limit {Ψ : Space ≃ₜ Space} (reg : RegularMove Ψ) (i : CurvedFace)
    {Y : ℕ → Space → Space} {X : Space → Space} (c : ∀ n, Continuous (Y n)) (cx : Continuous X)
    (lim : ∀ x, Tendsto (fun z : ℕ × Space => Y z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (X x))) :
    Tendsto (fun n => movedFlux Ψ i (Y n)) atTop (𝓝 (movedFlux Ψ i X)) := by
  have cm : cellMeasure = (volume : Measure Plane).restrict angularCell := by
    rw [cellMeasure,Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.prod_restrict,
      Measure.volume_eq_prod ℝ ℝ]
    rfl
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have sub : ∀ᵐ x ∂cellMeasure, x ∈ angularCell := by
    rw [cm]
    exact ae_restrict_mem cp.measurableSet
  have : IsFiniteMeasure cellMeasure := by
    rw [cm]
    exact ⟨by simpa using cp.measure_lt_top (μ := volume)⟩
  have a := (reg.area_smooth i).continuous
  have b := (reg.normal_smooth i).continuous
  have d : Continuous (movedPoint Ψ i) := Ψ.continuous.comp (i.ak.contDiff (n := 1)).continuous
  simp only [movedFlux,reg.flux_eq]
  refine limit_integral cp sub (fun n => a.mul (((c n).comp d).inner b))
    (a.mul ((cx.comp d).inner b)) ?_
  intro x
  have h := (lim _).comp (tendsto_id.prodMap (d.tendsto x))
  exact ((a.tendsto x).comp tendsto_snd).mul (h.inner ((b.tendsto x).comp tendsto_snd))

def slope (V B : Space → Space) (p : ℝ) (A : Space → Space) (x : Space) :=
  cross (cross (V x) (B x)) (A x) - secondFlux V B p x

def endFlux (V B : Space → Space) (p : ℝ) :=
  slope V B p (gradient (fun y => ⟪B y,V y⟫))

theorem slope_smooth (cv : ContDiff ℝ 2 V) (cb : ContDiff ℝ 1 B) (p : ℝ)
    {f : Space → ℝ} (cf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (slope V B p (gradient f)) := by
  have c : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp (cv.of_le (by norm_num))).clm_apply cb
  exact ((crossBilinear.contDiff.comp c).clm_apply (gradient_test cf).1).sub
    (second_smooth cv cb p)

theorem slope_div (cv : ContDiff ℝ 2 V) (cb : ContDiff ℝ 1 B) (p : ℝ)
    {f : Space → ℝ} (cf : ContDiff ℝ 2 f) (x : Space) :
    fieldDiv (slope V B p (gradient f)) x =
      ⟪frozen V B x,gradient f x⟫ - fieldDiv (secondFlux V B p) x := by
  have a : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp (cv.of_le (by norm_num))).clm_apply cb
  have b : ContDiff ℝ 1 (fun y => cross (cross (V y) (B y)) (gradient f y)) :=
    (crossBilinear.contDiff.comp a).clm_apply (gradient_test cf).1
  change fieldDiv ((fun y => cross (cross (V y) (B y)) (gradient f y)) - secondFlux V B p) x = _
  rw [fieldDiv,fderiv_sub (b.differentiable one_ne_zero x)
      ((second_smooth cv cb p).differentiable one_ne_zero x),divOp_sub,← fieldDiv,
    curl_div_pair a (gradient_test cf).1,show fieldCurl (gradient f) x = 0 from (gradient_test cf).2 x,inner_zero_left,sub_zero]
  rfl

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
