/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxAngular

/-! # A compact smoothing of an indicator with shape-independent gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open scoped Convolution

theorem smoothing :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Set Space, IsCompact D →
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ K) ∧
      (∀ x, ball x 1 ⊆ D → g x = 1) ∧ (∀ x, x ∉ cthickening 1 D → g x = 0) := by
  let b : ContDiffBump (0 : Space) := ⟨1/2,1,by norm_num,by norm_num⟩
  let w := b.normed volume
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)
  let M := L.precompL Space
  have c : ContDiff ℝ ∞ w := b.contDiff_normed
  have s : HasCompactSupport w := b.hasCompactSupport_normed
  have d : Integrable (fderiv ℝ w) :=
    (c.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (s.fderiv ℝ)
  refine ⟨∫ y, ‖fderiv ℝ w y‖,integral_nonneg (fun _ => by positivity),?_⟩
  intro D h
  let f := D.indicator (fun _ => (1:ℝ))
  have m : Measurable f := measurable_const.indicator h.measurableSet
  have j : Integrable f := (integrable_indicator_iff h.measurableSet).mpr
    (integrableOn_const h.measure_lt_top.ne)
  have u (x) : f x ∈ Icc (0:ℝ) 1 := by
    by_cases a : x ∈ D <;> simp [f,a]
  have iw : Integrable w := b.integrable_normed
  have pw (x) : 0 ≤ w x := b.nonneg_normed _
  have one : (∫ x, w x) = 1 := b.integral_normed
  refine ⟨w ⋆[L,volume] f,s.contDiff_convolution_left L c j.locallyIntegrable,?_,?_,?_,?_⟩
  · intro x
    have k : Integrable (fun y => w y * f (x-y)) := by
      apply iw.mono' (iw.aestronglyMeasurable.mul
        (m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      filter_upwards with y
      change ‖w y * f (x-y)‖ ≤ w y
      rw [Real.norm_of_nonneg (mul_nonneg (pw _) (u _).1)]
      exact mul_le_of_le_one_right (pw _) (u _).2
    change (∫ y, w y * f (x-y)) ∈ Icc (0:ℝ) 1
    exact ⟨integral_nonneg (fun y => mul_nonneg (pw y) (u _).1),
      (integral_mono k iw (fun y => mul_le_of_le_one_right (pw y) (u _).2)).trans one.le⟩
  · intro x
    rw [(s.hasFDerivAt_convolution_left L (c.of_le (by simp)) j.locallyIntegrable x).fderiv]
    apply norm_integral_le_of_norm_le d.norm
    filter_upwards with y
    change ‖M (fderiv ℝ w y) (f (x-y))‖ ≤ ‖fderiv ℝ w y‖
    by_cases e : x-y ∈ D
    · have a : M (fderiv ℝ w y) (f (x-y)) = fderiv ℝ w y := by
        ext v
        change (fderiv ℝ w y v) * f (x-y) = _
        simp [f,e]
      rw [a]
    simp [f,e]
  · intro x hx
    have e (y) (a : y ∈ ball x 1) : f y = 1 := indicator_of_mem (hx a) _
    have k := e _ (mem_ball_self (by norm_num))
    exact (ContDiffBump.normed_convolution_eq_right (φ:=b) (g:=f)
      (fun y hy => (e y hy).trans k.symm)).trans k
  intro x hx
  have e (y) (a : y ∈ ball x 1) : f y = 0 :=
    indicator_of_notMem (fun hy => hx (mem_cthickening_of_dist_le _ _ _ _ hy
      (by rw [dist_comm]; exact (mem_ball.mp a).le))) _
  have k := e _ (mem_ball_self (by norm_num))
  exact (ContDiffBump.normed_convolution_eq_right (φ:=b) (g:=f)
    (fun y hy => (e y hy).trans k.symm)).trans k

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
