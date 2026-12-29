/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStoreLocal

/-! # Total heat and installed capacity on the enlarged region -/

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
namespace Dilute


namespace Store
open Distributed
open scoped Interval
variable {D : Set Space} {B k C Δ t : ℝ} {q : ℝ → Space → ℝ}

theorem density_integral (p : 0 < k) (f : Space → ℝ) :
    (∫ x, k⁻¹ * f (back k x)) = k^2 * ∫ x, f x := by
  unfold back
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume f p.le,
    show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul]
  field_simp

theorem gain_total (p : 0 < k) (D : Set Space) (q : ℝ → Space → ℝ) (t : ℝ) :
    (∫ x, Distributed.gain (region k D) (channel k (k⁻¹^2) q) t x) =
      k^2 * ∫ x, Distributed.gain D q (t/k) x := by
  simp only [gain_eq p]
  exact density_integral p _

theorem capacity_total (p : 0 < k) (h : Source D B q) (C : ℝ) :
    (∫ x, Distributed.capacity (region k D) (C/k) x) =
      k^2 * ∫ x, Distributed.capacity D C x := by
  rw [h.total_capacity,Distributed.capacity,integral_indicator (compact p h.compact).measurableSet,
    setIntegral_const,smul_eq_mul,size p h.compact.measurableSet]
  field_simp

theorem power_total (p : 0 < k) (q : ℝ → Space → ℝ) (t : ℝ) :
    (∫ x, channel k (k⁻¹^2) q t x) = k * ∫ x, q (t/k) x := by
  simp only [channel,back,smul_eq_mul]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume (q (t/k)) p.le,
    show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul]
  field_simp

theorem energy_total (p : 0 < k) (h : Source D B q) (ht : t ∈ Icc 0 (k*10)) :
    let f := channel k (k⁻¹^2) q
    Integrable (Distributed.gain (region k D) f t) ∧
      (∫ x, Distributed.gain (region k D) f t x) =
        (∫ r in (0:ℝ)..t, ∫ x, f r x) := by
  obtain ⟨i,e⟩ := h.spatial_balance (clock_time p ht)
  constructor
  · rw [funext (gain_eq p D q t)]
    exact (i.comp_smul (inv_ne_zero p.ne')).const_mul k⁻¹
  simp only [gain_total p,power_total p]
  rw [e,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div
    (fun r => ∫ x, q r x) p.ne',zero_div,smul_eq_mul,sq,mul_assoc]

theorem stored_eq (d : 0 < C) (t : ℝ) (x : Space) :
    Distributed.excess D C (Distributed.temperature D q C) t x = Distributed.gain D q t x := by
  by_cases a : x ∈ D
  · rw [Distributed.excess,Distributed.capacity,indicator_of_mem a,Distributed.temperature,add_sub_cancel_left,
      mul_div_cancel₀ _ d.ne']
  rw [Distributed.excess,Distributed.capacity,indicator_of_notMem a,zero_mul,gain_off a]

end Store

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
