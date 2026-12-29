/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteStorePower

/-! # Local heat equation in seconds with the temperature in kelvin -/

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

theorem time (h : Source D B q) (x : Space) (k u v : ℝ) :
    IntervalIntegrable (fun t => intake (region k D) (channel k (k⁻¹^2) q) t x) volume u v := by
  simp only [in_region]
  have m : Measurable (fun t : ℝ => intake D q (t/k) (back k x)) :=
    h.intake_meas.comp ((measurable_id.div_const k).prodMk measurable_const)
  apply IntervalIntegrable.const_mul
  apply (intervalIntegrable_const (c:=B)).mono_fun' m.aestronglyMeasurable
  filter_upwards with t
  exact (Real.norm_of_nonneg (h.intake_bound (t/k) (back k x)).1).le.trans
    (h.intake_bound _ _).2

theorem local_ode {T : ℝ} (d : 0 ≤ T) (p : 0 < C) (z : Space)
    (a : IntervalIntegrable (fun t => intake D q t z) volume 0 T) :
    AbsolutelyContinuousOnInterval (fun t => Distributed.temperature D q C t z) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T),
      HasDerivAt (fun t => Distributed.temperature D q C t z) (intake D q t z / C) t ∧
      Distributed.capacity D C z * deriv (fun t => Distributed.temperature D q C t z) t = intake D q t z := by
  constructor
  · have k : AbsolutelyContinuousOnInterval (fun _ : ℝ => (300:ℝ)) 0 T :=
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
    have j := a.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    apply (k.add (j.const_mul C⁻¹)).congr
    intro t _
    simp only [Distributed.temperature,Distributed.gain,Pi.add_apply,div_eq_mul_inv,mul_comm]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae a.ae_hasDerivAt_integral] with t ht j
  have i : t ∈ uIcc (0:ℝ) T := by rwa [uIcc_of_le (d : (0:ℝ) ≤ T)]
  have d : HasDerivAt (fun s => Distributed.temperature D q C s z) (intake D q t z / C) t :=
    ((j i 0 left_mem_uIcc).div_const C).const_add 300
  refine ⟨d,?_⟩
  rw [d.deriv,Distributed.capacity]
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz,mul_div_cancel₀ _ p.ne']
  rw [indicator_of_notMem hz,zero_mul,intake,indicator_of_notMem hz]


end Store

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
