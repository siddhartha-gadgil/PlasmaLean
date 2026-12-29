/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandTiming

/-! # Retained helium as a multiple of the current production rate -/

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

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass


variable {k t c N : ℝ} {a : Preparation} {z : Zone a c N} {P : Parameters}

theorem factor (h : t ∈ Icc (0:ℝ) 10) :
    (∫ s in (0:ℝ)..t, Real.exp (0.043*(t-s))) < 12.5 := by
  let f := fun s => -Real.exp (0.043*(t-s))/0.043
  have d (s : ℝ) : HasDerivAt f (Real.exp (0.043*(t-s))) s := by
    have a := (((((hasDerivAt_id' s).const_sub t).const_mul
      (0.043:ℝ)).exp).neg).div_const 0.043
    convert! a using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f)
    (fun s _ => d s) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [f,sub_self,mul_zero,Real.exp_zero,sub_zero]
  have p := Real.exp_monotone (show 0.043*t ≤ 0.43 by linarith [h.2])
  rw [← sub_div,div_lt_iff₀ (by norm_num : (0:ℝ) < 0.043)]
  linarith only [p,loss_exp]

theorem inventory_bound (z : Zone a c N) (h : t ∈ Icc (0:ℝ) 10) :
    z.s.burn t < 12.5 * (Kernel.rates z.fit a.ht z.d).rate t := by
  let r := Kernel.rates z.fit a.ht z.d
  have nr : 0 < r.rate t := rate_pos z.d h
  rw [z.s.events h]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (factor h) nr)
  rw [← intervalIntegral.integral_mul_const]
  have i : ContinuousOn r.rate (Icc 0 t) := r.cR.mono (Icc_subset_Icc_right h.2)
  refine intervalIntegral.integral_mono_on h.1 (i.intervalIntegrable_of_Icc h.1)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro s hs
  exact (rate_compare z.d (hazard_lt z.fit a.ht z.d).le
    (Icc_subset_Icc_right h.2 hs) h hs.2).2

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
