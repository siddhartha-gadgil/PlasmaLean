/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeSharp

/-! # The number and laboratory-energy currents are causal in SI units -/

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


open Cuts.PhaseMoment

theorem kinetic_nonneg (i : Fin 4) (p : Space) : 0 ≤ SI.kinetic i p := by
  unfold SI.kinetic Capped.labWeight Capped.shellEnergy
  exact mul_nonneg (by norm_num [Fusion.keV])
    (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))))

variable (y : SI.System W)

/-- Testing by a nonnegative momentum weight preserves the causal
current bound. All velocities are those of the recorded system. -/
theorem weighted_speed (i : Fin 4) (t : ℝ) (z : Space)
    {w : Space → ℝ} (c : ContDiff ℝ ∞ w) (p : ∀ x, 0 ≤ w x) :
    ‖mean (y.u i).R (transport (y.u i).f (y.u i).V w) t z‖ ≤
      SI.light * (y.u i).moment w t z := by
  unfold Capped.moment PhaseMoment.mean
  rw [mul_comm,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((((y.u i).parts c).slice t z).mul_const _)
  filter_upwards [(y.u i).bd t z] with q h
  have e := mul_nonneg (p q) h.1.1
  rw [part,Cuts.transport,norm_smul,y.velocity,Real.norm_of_nonneg e]
  exact mul_le_mul_of_nonneg_left (SI.speed_le _ _) e

theorem number_speed (i : Fin 4) (t : ℝ) (z : Space) :
    ‖y.flux i t z‖ ≤ SI.light * (y.u i).number t z :=
  weighted_speed y i t z (w:=fun _ => 1) contDiff_const (fun _ => zero_le_one)

theorem energy_speed (i : Fin 4) (t : ℝ) (z : Space) :
    ‖y.energyFlux i t z‖ ≤ SI.light * (y.u i).moment (SI.kinetic i) t z :=
  weighted_speed y i t z (SI.smooth i) (kinetic_nonneg i)

theorem lab_speed (t : ℝ) (z : Space) :
    ‖y.rate t z‖ ≤ SI.light * y.lab t z := by
  simp only [SI.System.rate,SI.System.lab,Finset.sum_apply,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => energy_speed y i t z)

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
