/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIdealLaunch

/-! # Physical power density and local energy at every endpoint of the pulse -/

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
variable {D : Set Space} {B k C Δ t : ℝ} {q : ℝ → Space → ℝ}

theorem compact (p : 0 < k) (h : IsCompact D) : IsCompact (region k D) :=
  (Homeomorph.smulOfNeZero k⁻¹ (inv_ne_zero p.ne') (α := Space)).isCompact_preimage.mpr h

theorem in_region (k t : ℝ) (q : ℝ → Space → ℝ) (x : Space) :
    intake (region k D) (channel k (k⁻¹^2) q) t x =
      k⁻¹^2 * intake D q (t/k) (back k x) := by
  by_cases h : back k x ∈ D <;> simp [intake,region,channel,h]

theorem integrated (p : 0 < k) (q : ℝ → Space → ℝ) (t : ℝ) (x : Space) :
    (∫ r in (0:ℝ)..t, channel k (k⁻¹^2) q r x) =
      k⁻¹ * (∫ r in (0:ℝ)..(t/k), q r (back k x)) := by
  simp only [channel,smul_eq_mul,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_div (fun r => q r (back k x)) p.ne',zero_div,smul_eq_mul]
  field_simp

theorem gain_eq (p : 0 < k) (D : Set Space) (q : ℝ → Space → ℝ) (t : ℝ) (x : Space) :
    Distributed.gain (region k D) (channel k (k⁻¹^2) q) t x =
      k⁻¹ * Distributed.gain D q (t/k) (back k x) := by
  simp only [Distributed.gain,in_region]
  exact integrated p (intake D q) t x

theorem temperature_eq (p : 0 < k) (t : ℝ) (x : Space) :
    Distributed.temperature (region k D) (channel k (k⁻¹^2) q) (C/k) t x =
      Distributed.temperature D q C (t/k) (back k x) := by
  rw [Distributed.temperature,gain_eq p,Distributed.temperature,div_eq_inv_mul C,
    mul_div_mul_left _ _ (inv_ne_zero p.ne')]

theorem all_times (p : 0 < k) (h : Source D B q) :
    ∀ᵐ x, ∀ t ∈ Icc 0 (k*10),
      Distributed.gain (region k D) (channel k (k⁻¹^2) q) t x =
        ∫ r in (0:ℝ)..t, channel k (k⁻¹^2) q r x := by
  have u := Measure.quasiMeasurePreserving_smul (volume : Measure Space) (inv_ne_zero p.ne')
  filter_upwards [u.ae h.all_prefixes] with x hx t ht
  rw [gain_eq p,integrated p]
  exact congrArg (k⁻¹ * ·) (hx _ (clock_time p ht))

theorem isolated (p : 0 < k) (h : Source D B q) (ht : t ∈ Icc 0 (k*10)) :
    ∀ᵐ x, x ∉ region k D → channel k (k⁻¹^2) q t x = 0 := by
  have u := Measure.quasiMeasurePreserving_smul (volume : Measure Space) (inv_ne_zero p.ne')
  filter_upwards [u.ae (h.isolated _ (clock_time p ht))] with x hx m
  have e : q (t/k) (back k x) = 0 := hx m
  simp only [channel,e,smul_zero]

end Store

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
