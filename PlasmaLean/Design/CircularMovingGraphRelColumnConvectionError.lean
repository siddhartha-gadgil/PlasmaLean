/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvection

/-! # Transport commutators in the translated variables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

variable {V : Y → Y} {F k : Y → ℝ}

def driftError (F k : Y → ℝ) (V : Y → Y) (x : Y) :=
  ∫ u, fderiv ℝ k u (V x - V (x-u)) * (F (x-u) - F x)

theorem commute_flow (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (s : HasCompactSupport k) (v : Limited V) (x : Y)
    (h : Integrable (fun u => fderiv ℝ k u (V x - V (x-u))))
    (mean : (∫ u, fderiv ℝ k u (V x - V (x-u))) = 0) :
    fderiv ℝ (sweep F k) x (V x) - convection F k V x = driftError F k V x := by
  have a := sweep_first_int j c s x (V x)
  have l := flowPair_int j (c.of_le (by simp)) s v x
  have z : (∫ u, fderiv ℝ k (x-u) (V x - V (x-(x-u))) * F x) = 0 := by
    rw [integral_mul_const,integral_sub_left_eq_self (fun u =>
      fderiv ℝ k u (V x - V (x-u))) volume x,mean,zero_mul]
  have t := (h.mul_const (F x)).comp_sub_left x
  rw [sweep_deriv j c s,sweep,convection,← integral_sub a l]
  let I u := fderiv ℝ k u (V x - V (x-u)) * (F (x-u) - F x)
  change _ = ∫ u, I u
  rw [← integral_sub_left_eq_self I volume x]
  refine Eq.trans ?_ ((integral_sub (a.sub l) t).symm.trans ?_)
  · simp only [z,sub_zero,Pi.sub_apply]
  apply integral_congr_ae
  filter_upwards with y
  simp only [I,Pi.sub_apply,sub_sub_cancel,flowPair,map_sub]
  ring

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
