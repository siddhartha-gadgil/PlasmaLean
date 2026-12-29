/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalReadout

/-! # Integrated slice bounds uniform over every subinterval -/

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


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

/-- The observation has an absolutely bounded error per unit time,
on all time intervals. The first three functions vanish at launch. -/
structure Tracks (m n δ : ℝ) (F X Y : ℝ → ℝ) : Prop where
  start : F 0 = 0
  first : X 0 = 0
  second : Y 0 = 0
  regular : ContinuousOn F Retain.I
  inc : ∀ {s t : ℝ}, s ∈ Retain.I → t ∈ Retain.I → s ≤ t →
    |F t - F s - (m*(X t-X s) + n*(Y t-Y s))| ≤ δ*(t-s)

theorem Tracks.prefix {m n δ t : ℝ} {F X Y : ℝ → ℝ}
    (e : Tracks m n δ F X Y) (h : t ∈ Retain.I) : |F t - (m*X t+n*Y t)| ≤ δ*t := by
  simpa only [e.start,e.first,e.second,sub_zero] using e.inc (by norm_num [Retain.I]) h h.1

theorem tracks_primitive {m n δ : ℝ} {f x y : ℝ → ℝ}
    (mf : IntegrableOn f Retain.I) (mx : ContinuousOn x Retain.I)
    (my : ContinuousOn y Retain.I)
    (estimate : ∀ t ∈ Retain.I, |f t - (m*x t + n*y t)| ≤ δ) :
    Tracks m n δ (fun t => ∫ u in (0:ℝ)..t, f u)
      (fun t => ∫ u in (0:ℝ)..t, x u) (fun t => ∫ u in (0:ℝ)..t, y u) := by
  refine ⟨by simp,by simp,by simp,?_,?_⟩
  · have e : uIcc (0:ℝ) 10 = Retain.I := uIcc_of_le (by norm_num)
    rw [← e]
    exact intervalIntegral.continuousOn_primitive_interval (e.symm ▸ mf)
  intro s t hs ht le
  have h : Icc s t ⊆ Retain.I := Icc_subset_Icc hs.1 ht.2
  have j {u v : ℝ} (k : u ≤ v) (a : Icc u v ⊆ Retain.I) :
      IntervalIntegrable f volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le k).mpr (mf.mono_set a)
  have ix := (mx.mono h).intervalIntegrable_of_Icc (μ:=volume) le
  have iy := (my.mono h).intervalIntegrable_of_Icc (μ:=volume) le
  have u := j le h
  have v := j hs.1 (Icc_subset_Icc_right hs.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals v u,
    ← intervalIntegral.integral_add_adjacent_intervals (Control.usable hs mx) ix,
    ← intervalIntegral.integral_add_adjacent_intervals (Control.usable hs my) iy,
    add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ix.const_mul m) (iy.const_mul n),
    ← intervalIntegral.integral_sub u ((ix.const_mul m).add (iy.const_mul n))]
  rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr le)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le le]
  exact fun r hr => by rw [Real.norm_eq_abs]; exact estimate r (h (Ioc_subset_Icc_self hr))

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
