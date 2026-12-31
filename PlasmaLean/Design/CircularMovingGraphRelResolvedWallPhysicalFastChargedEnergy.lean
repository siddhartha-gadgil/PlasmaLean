/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedPowerLimit

/-! # Identifying the three separate physical D–T kinetic energy flows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged
open Rel.Kernel.Local

variable {U : Cell} {A : Calibrated} {P : Parameters}

def energyWeight (i : Fin 6) := place i (shellK (masses i))

theorem energy_cont (i : Fin 6) : Continuous (energyWeight i) :=
  continuous_prod_of_discrete_left.mpr (Operation.slot_cont _
    (shellK_smooth (masses_pos i)).continuous)

theorem produced (h : Packed P M L U) :
    powerTest A P (energyWeight 4) U = Operation.produced A P U := by
  rw [powerTest,energyWeight,Operation.slot,Operation.produced,
    ← score_raw P _ h.fuel,← Reaction.birthK,Reaction.birthK_eq]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [species_ae (fusion_ae A h.fuel) (4:Fin 6)] with p q
  rw [q,(Reaction.net_slots P U p).2.2.2.2.1,mul_assoc]
  rfl

theorem neutron (h : Packed P M L U) :
    powerTest A P (energyWeight 5) U =
      Rel.Q * Operation.events A P U + Operation.lossK A P U - Operation.produced A P U := by
  rw [powerTest,energyWeight,Operation.slot,← Operation.neutron_kinetic A h,Operation.kinetic]
  apply integral_congr_ae
  filter_upwards with p
  simp [fusion,rawLaw,Reaction.place]

def fuelWeight (z : Species.Momentum) := -(energyWeight 0 z + energyWeight 1 z)

theorem fuel_cont : Continuous fuelWeight := ((energy_cont 0).add (energy_cont 1)).neg

theorem consumed (h : Packed P M L U) :
    powerTest A P fuelWeight U = Operation.lossK A P U := by
  have j := Operation.fuel_kinetic A h
  have w (i : Fin 6)
      (q : i = 0 ∨ i = 1) :
      (∫ z, fusion A P U z * energyWeight i z ∂Species.μ) = Operation.kinetic A P U i := by
    rw [energyWeight,Operation.slot,Operation.kinetic]
    apply integral_congr_ae
    filter_upwards with p
    rcases q with rfl | rfl <;> simp [fusion,rawLaw,Reaction.place]
  have a := power_integrable A h.fuel (energy_cont 0)
  have b := power_integrable A h.fuel (energy_cont 1)
  simp only [powerTest,fuelWeight,mul_neg,mul_add,integral_neg]
  rw [integral_add a b,w 0 (Or.inl rfl),w 1 (Or.inr rfl),j,neg_neg]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
