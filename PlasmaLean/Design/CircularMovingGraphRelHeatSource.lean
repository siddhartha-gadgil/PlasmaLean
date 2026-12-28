/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyRegular
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallCollar

/-! # Local heat input in SI units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

/-- A power density in watts per cubic metre with a compact region of
deposition. Spatial exceptional sets may depend on the observation time. -/
structure Source (D : Set Space) (B : ℝ) (q : ℝ → Space → ℝ) : Prop where
  compact : IsCompact D
  meas : Measurable (Function.uncurry q)
  bound : ∀ t x, q t x ∈ Icc 0 B
  isolated : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x, x ∉ D → q t x = 0

/-- Pointwise representative on the prescribed set of reservoirs. -/
def intake (D : Set Space) (q : ℝ → Space → ℝ) (t : ℝ) := D.indicator (q t)

/-- Local energy density gained from the start of the pulse, in joules per cubic metre. -/
def gain (D : Set Space) (q : ℝ → Space → ℝ) (t : ℝ) (x : Space) :=
  ∫ r in (0:ℝ)..t, intake D q r x

variable {D : Set Space} {B s t : ℝ} {q : ℝ → Space → ℝ}

/-- The uniform bound is necessarily nonnegative. -/
theorem Source.nonneg (h : Source D B q) : 0 ≤ B :=
  (h.bound 0 0).1.trans (h.bound 0 0).2

/-- The local power is unchanged spatially almost everywhere at each time. -/
theorem Source.intake_eq (h : Source D B q) (ht : t ∈ Icc (0:ℝ) 10) :
    intake D q t =ᵐ[volume] q t := by
  filter_upwards [h.isolated t ht] with x e
  by_cases a : x ∈ D
  · exact indicator_of_mem a _
  exact (indicator_of_notMem a _).trans (e a).symm

/-- The restricted power has a joint measurable representative. -/
theorem Source.intake_meas (h : Source D B q) : Measurable (Function.uncurry (intake D q)) :=
  h.meas.indicator (measurable_snd h.compact.measurableSet)

/-- The local power is nonnegative and uniformly bounded. -/
theorem Source.intake_bound (h : Source D B q) (t : ℝ) (x : Space) :
    intake D q t x ∈ Icc 0 B := by
  by_cases a : x ∈ D
  · rw [intake,indicator_of_mem a]
    exact h.bound t x
  rw [intake,indicator_of_notMem a]
  exact ⟨le_rfl,h.nonneg⟩

/-- Every individual reservoir receives an integrable rate. -/
theorem Source.time (h : Source D B q) (x : Space) (s t : ℝ) :
    IntervalIntegrable (fun r => intake D q r x) volume s t := by
  have m : Measurable (fun r => intake D q r x) :=
    h.intake_meas.comp (measurable_id.prodMk measurable_const)
  apply (intervalIntegrable_const (c:=B)).mono_fun' m.aestronglyMeasurable
  filter_upwards with r
  exact (Real.norm_of_nonneg (h.intake_bound r x).1).le.trans (h.intake_bound r x).2

/-- No exchange with neighbouring reservoirs. Energy differences come only from local input. -/
theorem Source.local_balance (h : Source D B q) (x : Space) (s t : ℝ) :
    gain D q s x + (∫ r in s..t, intake D q r x) = gain D q t x :=
  intervalIntegral.integral_add_adjacent_intervals (h.time x 0 s) (h.time x s t)

/-- A uniform pointwise energy guarantee including initial and final times. -/
theorem Source.gain_bound (h : Source D B q) (ht : t ∈ Icc (0:ℝ) 10) (x : Space) :
    gain D q t x ∈ Icc 0 (10 * B) := by
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun r _ => (h.intake_bound r x).1),?_⟩
  have m := intervalIntegral.integral_mono_on ht.1 (h.time x 0 t) (intervalIntegrable_const (c:=B))
    (fun r _ => (h.intake_bound r x).2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at m
  exact m.trans (mul_le_mul_of_nonneg_right ht.2 h.nonneg)

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
