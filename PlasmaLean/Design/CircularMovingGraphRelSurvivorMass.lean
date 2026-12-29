/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalRate

/-! # Fuel survivor mass and unnormalised reaction intensity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

def mass (μ : Measure X) (u : ℝ → X → ℝ) (t : ℝ) := ∫ x, u t x ∂μ

def activity (μ : Measure X) (ν : Measure Y) (k : X × Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) :=
  ∫ z, events k u v t z ∂μ.prod ν

def mean (μ : Measure X) (ν : Measure Y) (k : X × Y → ℝ)
    (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) :=
  activity μ ν k u v t / mass μ u t ^ 2

include d

omit [IsProbabilityMeasure ν] in
theorem survivor_int (ht : t ∈ Icc 0 S) : Integrable (u t) μ :=
  .of_bound (d.du t ht).1.aestronglyMeasurable 1 (ae_of_all _ (d.survivor_norm ht))

theorem mass_pos (ht : t ∈ Icc 0 S) : 0 < mass μ u t := by
  have h := integral_mono (integrable_const (μ:=μ) (0.42:ℝ)) (survivor_int d ht)
    (fun x => (d.fraction ht x).1)
  rw [integral_const,probReal_univ,one_smul] at h
  exact lt_of_lt_of_le (by norm_num) h

omit [IsProbabilityMeasure ν] in
theorem mass_zero : mass μ u 0 = 1 := by simp [mass,d.init₁]

omit [IsProbabilityMeasure ν] in
theorem mass_continuous : ContinuousOn (mass μ u) (Icc 0 S) := by
  unfold mass
  simpa only [one_mul] using
    d.survivor_continuous (G:=fun _ => 1) measurable_const (b:=1) (fun _ => by simp)

theorem activity_continuous : ContinuousOn (activity μ ν k u v) (Icc 0 S) := by
  have qn : q/4 ≠ 0 := by linarith [d.scale.1]
  have a : (fun s => eventRate μ ν q k u v s / (q/4)) = activity μ ν k u v := by
    funext s
    exact mul_div_cancel_left₀ _ qn
  rw [← a]
  exact d.continuous_eventRate.div_const _

theorem mass_deriv (h : t ∈ Ioo 0 S) :
    HasDerivAt (mass μ u) (-(q/2)*activity μ ν k u v t) t := by
  unfold mass
  simpa only [one_mul,activity,events] using
    d.derivative h (G:=fun _ => 1) measurable_const (b:=1) (fun _ => by simp)

theorem mean_continuous : ContinuousOn (mean μ ν k u v) (Icc 0 S) :=
  (activity_continuous d).div ((mass_continuous d).pow 2)
    (fun _ h => pow_ne_zero _ (mass_pos d h).ne')

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
