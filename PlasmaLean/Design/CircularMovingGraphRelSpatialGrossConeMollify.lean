/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeSurvive

/-! # Smoothing a time-dependent causal weight without increasing its speed -/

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
open scoped ContDiff ENNReal

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


open scoped Convolution

def Growing (f : ℝ × Space → ℝ) : Prop :=
  ∀ x y, dist x.2 y.2 ≤ SI.light * (y.1-x.1) → f x ≤ f y

theorem Growing.derivative (h : Growing f) (c : ContDiff ℝ ∞ f)
    (z : ℝ × Space) (r : ℝ) (v : Space) (e : ‖v‖ ≤ SI.light*r) :
    0 ≤ fderiv ℝ f z (r,v) := by
  let F (u : ℝ) := z + u • (r,v)
  have m : Monotone (f ∘ F) := by
    intro i j h'
    apply h
    change dist (z.2 + i • v) (z.2 + j • v) ≤ SI.light*((z.1+j*r)-(z.1+i*r))
    rw [dist_add_left,dist_comm,dist_eq_norm,← sub_smul,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr h')]
    exact (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr h')).trans_eq (by ring)
  have a : HasDerivAt F (r,v) 0 := by
    simpa only [F,id_eq,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (r,v)).const_add z)
  have k := (HasFDerivAt.comp_hasDerivAt (l:=f) 0
    (c.differentiable (by simp) (F 0)).hasFDerivAt a).nonneg_of_monotone m
  simpa only [F,zero_smul,add_zero] using k

/-- Spacetime convolution preserves monotonicity along every causal ray.
If the input is constant near a point, the smoothed value there is exact. -/
theorem Growing.mollify (h : Growing f) (c : Continuous f)
    (u : ∀ x, f x ∈ Icc (0:ℝ) 1) {r : ℝ} (p : 0 < r) :
    ∃ g : ℝ × Space → ℝ, ContDiff ℝ ∞ g ∧ Growing g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      ∀ x, (∀ y ∈ ball x r, f y = f x) → g x = f x := by
  let b : ContDiffBump (0 : ℝ × Space) := ⟨r/2,r,half_pos p,half_lt_self p⟩
  let μ : Measure (ℝ × Space) := Measure.addHaar
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)
  let g := b.normed μ ⋆[L,μ] f
  let w := b.normed μ
  have iw : Integrable w μ := b.integrable_normed
  have pw (x) : 0 ≤ w x := b.nonneg_normed _
  have one : (∫ x, w x ∂μ) = 1 := b.integral_normed
  have eq (x) : g x = ∫ y, w y * f (x-y) ∂μ := rfl
  have i (x : ℝ × Space) : Integrable (fun y => w y * f (x-y)) μ := by
    apply iw.mono' (iw.aestronglyMeasurable.mul
      (c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    filter_upwards with y
    change ‖w y * f (x-y)‖ ≤ w y
    rw [Real.norm_of_nonneg (mul_nonneg (pw _) (u _).1)]
    exact mul_le_of_le_one_right (pw _) (u _).2
  refine ⟨g,b.hasCompactSupport_normed.contDiff_convolution_left L b.contDiff_normed
    c.locallyIntegrable,?_,?_,fun _ z => ContDiffBump.normed_convolution_eq_right z⟩
  · intro x y j
    apply integral_mono (i x) (i y)
    intro z
    apply mul_le_mul_of_nonneg_left _ (pw z)
    apply h
    simpa only [Prod.fst_sub,Prod.snd_sub,dist_sub_right,sub_sub_sub_cancel_right] using j
  intro x
  rw [eq]
  exact ⟨integral_nonneg (fun y => mul_nonneg (pw y) (u _).1),
    (integral_mono (i x) iw (fun y => mul_le_of_le_one_right (pw y) (u _).2)).trans one.le⟩

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
