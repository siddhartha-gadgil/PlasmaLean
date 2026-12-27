/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundAmpere
public import PlasmaLean.Design.CircularMovingNewtonMass
public import PlasmaLean.Design.CircularMovingWeakCross
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import PlasmaLean.Design.CircularMovingGraphPulseFamily

/-! # Incident fields for the relativistic phase transport -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
open Fields MeasureTheory Set Filter Topology MaxwellGroup CoilControl
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open scoped ENNReal NNReal ContDiff
open Newtonian Fields.QSRank Vacuum SmoothBoundary Metric
open scoped RealInnerProductSpace

def traceMap : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := divOp
    map_add' := by intros; simp [divOp,Finset.sum_add_distrib]
    map_smul' := by intros; simp [divOp,Finset.mul_sum] }

theorem trace_one (v : Space) (a : Space →L[ℝ] ℝ) :
    traceMap (a.smulRight v) = a v := by
  have e : ∑ i, v i • coordVec i = v := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three,coordVec]
  have d := congrArg a e
  rw [map_sum] at d
  simp only [map_smul,smul_eq_mul] at d
  change divOp _ = _
  simpa [divOp,mul_comm] using d

def multiply : Space →L[ℝ] ℝ →L[ℝ] Space := (ContinuousLinearMap.lsmul ℝ ℝ).flip

variable (k : Kernel) {H : Space → Space}

theorem div_convolution (h : LocallyIntegrable H volume) (x : Space) :
    fieldDiv (fun u => ∫ y, k.f (u-y) • H y) x =
      -(∫ y, fderiv ℝ (fun v => k.f (x-v)) y (H y)) := by
  have a := k.compact.hasFDerivAt_convolution_right multiply h
    (k.smooth.of_le (by simp)) x
  have i := (k.compact.fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.precompR Space multiply) h (k.smooth.continuous_fderiv (by simp)) x
  change traceMap (fderiv ℝ (convolution H k.f multiply volume) x) = _
  rw [a.fderiv,convolution,← traceMap.integral_comp_comm i,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  change traceMap ((fderiv ℝ k.f (x-y)).smulRight (H y)) = _
  have d := ((k.smooth.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x))
  rw [trace_one]
  erw [d.fderiv]
  simp

theorem div_cross_const (H : Space → Space) (x : Space) (d : DifferentiableAt ℝ H x)
    (e : Space) : fieldDiv (fun y => cross e (H y)) x = -⟪e,fieldCurl H x⟫ := by
  change fieldDiv (crossBilinear e ∘ H) x = _
  rw [fieldDiv,fderiv_comp x (crossBilinear e).differentiableAt d,(crossBilinear e).fderiv]
  simp [divOp,fieldCurl,curlOp,PiLp.inner_apply,Fin.sum_univ_three,crossBilinear_apply,
    cross,crossProduct]
  ring

theorem local_action (A : Space →L[ℝ] Space) (h : LocallyIntegrable H volume) :
    LocallyIntegrable (A ∘ H) volume := by
  intro x
  obtain ⟨s,i,z⟩ := h x
  exact ⟨s,i,A.integrable_comp z⟩

variable {κ : ℝ} {J : Space → Space} (b : BoundedWinding κ J) (h : MemLp (volumeField κ J) 2 volume)
include b

theorem div_incident (t : ℝ) (x : Space) : fieldDiv ((incident h k).val t) x = 0 := by
  rw [funext (incident_convolution h k t),div_convolution k (h.locallyIntegrable (by norm_num))]
  have c : ContDiff ℝ 1 (fun v => k.f (x-v)) :=
    (k.smooth.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  rw [(solenoidal b _ c (k.compact.comp_homeomorph (Homeomorph.subLeft x))
    (subset_univ _)).2,neg_zero]

theorem curl_incident (t : ℝ) (x : Space) :
    fieldCurl ((incident h k).val t) x = κ • ∫ y, k.f (x-y) • J y := by
  let V := (incident h k).val t
  let U := volumeField κ J
  have m := h.locallyIntegrable (by norm_num)
  have c : ContDiff ℝ 1 (fun v => k.f (x-v)) :=
    (k.smooth.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have p : HasCompactSupport (fun v => k.f (x-v)) :=
    k.compact.comp_homeomorph (Homeomorph.subLeft x)
  apply ext_inner_left ℝ
  intro e
  have f : (fun y => cross e (V y)) =
      (fun u => ∫ y, k.f (u-y) • (crossBilinear e ∘ U) y) := by
    funext u
    change crossBilinear e ((incident h k).val t u) = _
    rw [incident_convolution,← (crossBilinear e).integral_comp_comm
      (show Integrable (fun y => k.f (u-y) • volumeField κ J y) volume from
        k.compact.convolutionExists_right multiply m k.smooth.continuous u)]
    simp [U]
  have d := div_cross_const V x ((incident h k).diff t x) e
  rw [f,div_convolution k (local_action (crossBilinear e) m)] at d
  have i : Integrable (fun y => k.f (x-y) • J y) :=
    k.compact.convolutionExists_right multiply b.integrable.locallyIntegrable k.smooth.continuous x
  rw [real_inner_smul_right,← integral_inner i]
  refine (neg_injective d.symm).trans ((ampere b c p e).2.trans ?_)
  simp only [real_inner_smul_right]

end PlasmaLean.Circular.Construction.Flow.Persist.RelBackground
