/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartSystem

/-! # Discounting the transformed source and occupation measures -/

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


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


def discount (x : State) := (factor x.1)⁻¹

theorem discount_pos (x : State) : 0 < discount x := inv_pos.mpr (factor_pos _)

theorem discount_meas : Measurable discount := (factor_meas.comp measurable_fst).inv

theorem discount_weight {μ : Measure State} {r : State → ℝ} (m : Measurable r) :
    weight (weight μ r) discount = weight μ (fun z => r z * discount z) := by
  unfold weight
  rw [← withDensity_mul _ m.ennreal_ofReal discount_meas.ennreal_ofReal]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul' (discount_pos z).le).symm

theorem discount_occupation (D : Set Space) (y : SI.System W) (i : Fin 4) :
    weight (occupied D (system y) i 0 10) discount = occupied D y i 0 10 := by
  rw [occupied,discount_weight (plasma_meas _ _)]
  change weight (box D y i 0 10) _ = weight _ _
  congr 1
  funext z
  rw [plasma_scaled,discount,mul_comm,← mul_assoc,inv_mul_cancel₀ (factor_pos _).ne',
    one_mul]

def recycle (a : State → ℝ) (z : State) := 3 - a z

theorem recycle_meas (m : Measurable a) : Measurable (recycle a) :=
  measurable_const.sub m

theorem source_nonneg (d : Regular D) (c : ∀ z, a z ≤ 3)
    (b : ∀ᵐ z ∂box D y i 0 10, 0 ≤ gross y i a z) :
    ∀ᵐ z ∂box D (system y) i 0 10, 0 ≤ signed (system y) i z := by
  change ∀ᵐ z ∂box D y i 0 10, _
  filter_upwards [b,plasma_nonneg d y i 0 10] with z k p
  rw [signed_scaled]
  apply mul_nonneg (factor_pos _).le
  unfold gross at k
  linarith [mul_le_mul_of_nonneg_right (c z) p]

theorem immortal (d : Regular D) (c : ∀ z, a z ≤ 3)
    (b : ∀ᵐ z ∂box D y i 0 10, 0 ≤ gross y i a z) :
    removed D (system y) i = 0 := by
  unfold removed weight
  rw [← withDensity_zero (μ:=box D (system y) i 0 10)]
  apply withDensity_congr_ae
  filter_upwards [source_nonneg d c b] with _ l
  exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr l)

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
