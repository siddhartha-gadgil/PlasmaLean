/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentIntegrate

/-! # The quadratic remainder for the actual path integral -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


/-- The vector displacement of a path is the integral of its velocity.
This uses the finite-dimensional fundamental theorem in Tau Ceti. -/
theorem motion_integral {u : ℝ → Space} (h : Trajectory D a b u)
    (p : Space) (st : s ≤ t) :
    ⟪p,u t-u s⟫ = ∫ v in s..t, ⟪p,deriv u v⟫ := by
  have q : AbsolutelyContinuousOnInterval u s t :=
    (lipschitz h).lipschitzOnWith.absolutelyContinuousOnInterval
  have i := q.intervalIntegrable_deriv_of_finiteDimensional
  rw [← q.integral_deriv_eq_sub_of_finiteDimensional,
    intervalIntegral.integral_of_le st,intervalIntegral.integral_of_le st]
  exact (integral_inner (i.1) p).symm

theorem path_int (h : SpatialLaw D ρ S μ B E X) (F : C(Space,Space))
    (s t : ℝ) (y : Y) :
    IntervalIntegrable (fun u => ⟪F (X y u),deriv (X y) u⟫) volume s t := by
  obtain ⟨C,k⟩ := vector_bound h F
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    (meas_inner (F.continuous.comp (h.motion y).continuous).measurable
      (measurable_deriv _)).aestronglyMeasurable (C*SI.light)
  exact ae_of_all _ fun u => (norm_inner_le_norm _ _).trans (mul_le_mul (k y u)
    (speed (h.motion y) u) (norm_nonneg _) ((norm_nonneg _).trans (k y u)))

theorem path_error (h : SpatialLaw D ρ S μ B E X) (f : Field) (st : s ≤ t) (y : Y) :
    ‖line X f.v s t y - displacement X f s t y‖ ≤ f.L * (SI.light*(t-s))^2 := by
  have a := path_int h f.v s t y
  have b := path_int h (ContinuousMap.const _ (f.v (X y s))) s t y
  simp only [ContinuousMap.const_apply] at b
  unfold line testVelocity displacement
  rw [motion_integral (h.motion y) _ st,← intervalIntegral.integral_sub a b]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=f.L * (SI.light*(t-s)) * SI.light) ?_).trans_eq ?_
  · intro u hu
    rw [uIoc_of_le st] at hu
    have m := ((h.motion y).speed _ _ hu.1.le).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub hu.2 le_rfl) light_pos.le)
    have k := f.lip (X y u) (X y s)
    rw [dist_comm] at k
    rw [← inner_sub_left]
    have j := k.trans (mul_le_mul_of_nonneg_left m f.pos)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul j
      (speed (h.motion y) u) (norm_nonneg _) ((norm_nonneg _).trans j))
  · rw [abs_of_nonneg (sub_nonneg.mpr st)]
    ring

theorem line_error (h : SpatialLaw D ρ S μ B E X) (f : Field) (st : s ≤ t) :
    |(∫ u in s..t, current μ X f.v u) - ∫ y, displacement X f s t y ∂μ| ≤
      μ.real univ * (f.L * (SI.light*(t-s))^2) := by
  let := h.finite
  rw [← fubini h _ st,← integral_sub (line_int h _ st) (displacement_int h f st),
    ← Real.norm_eq_abs,← smul_eq_mul,← integral_const]
  exact norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ (path_error h f st))

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
