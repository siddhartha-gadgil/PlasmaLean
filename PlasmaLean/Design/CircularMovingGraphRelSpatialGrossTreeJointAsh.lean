/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointConditionalRecord

/-! # The measured thermal helium source is a calibrated momentum redraw -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


/-- Number of conversions per unit of physical time and volume. -/
def turnover (b : Calibrated) (u : Mild.Cell) : ℝ := 10^20 * Operation.transfers b u

theorem turnover_nonneg (h : Planar.Kinetic.Packed P M L u) (b : Calibrated) :
    0 ≤ turnover b u := by
  have e : 0 ≤ rawFast u := by
    apply integral_nonneg_of_ae
    filter_upwards [Reaction.species_ae h.box 4] with v k
    exact mul_nonneg ((Window.fast 0 le_rfl).input v).1 k.1
  rw [turnover,Operation.transfers,← mul_assoc]
  exact mul_nonneg (strength_nonneg h b) (mul_nonneg (by norm_num) e)

/-- Slot 3 receives only the converted population, in the ash profile.
The coefficient belongs to the original slot-4 cell. -/
theorem ash_slot (h : Planar.Kinetic.Packed P M L u) (b : Calibrated) :
    ∀ᵐ v ∂volume, (10:ℝ)^20 * rawLaw b P u (3,v) = turnover b u * b.ash.density v := by
  have k := (Mild.physical_fuels P h.fuel le_rfl).net
  filter_upwards [Reaction.species_ae k 3] with v e
  have d := (Reaction.net_slots P u v).2.2.2.1
  unfold rawLaw turnover Operation.transfers
  rw [← e,d]
  norm_num [Reaction.place]
  ring

theorem ash_slice (g : Operation.Cells P M L w) (h : Thermal y b P w)
    (t : ℝ) (x : Space) :
    sourceSlice (y.u 3) t x =
      ENNReal.ofReal (turnover b (w t (Spatial.back x))) • b.ash.law := by
  have e := g.packed t (Spatial.back x)
  unfold sourceSlice PhaseMoment.cap Profile.law
  rw [← withDensity_indicator measurableSet_ball,
    ← withDensity_smul _ b.ash.window.smooth.continuous.measurable.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [h.source 3 t x,ash_slot e b] with v s k
  change (10:ℝ)^20 * rawLaw b P (w t (Spatial.back x)) (3,v) =
    (ball (0:Space) (y.u 3).R).indicator ((y.u 3).S t x) v at s
  rw [s] at k
  rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (turnover_nonneg e b),← k]
  by_cases j : v ∈ ball (0:Space) (y.u 3).R
  · rw [indicator_of_mem j,indicator_of_mem j]
  rw [indicator_of_notMem j,indicator_of_notMem j,ENNReal.ofReal_zero]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
