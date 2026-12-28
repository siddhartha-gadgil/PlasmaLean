/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostProducts
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostPerformance

/-! # Prefix identities and alternative preparation-loss conventions -/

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

namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {a : Preparation} {c N t q : ℝ} (z : Zone a c N)

/-- Remaining preparation loss, in keV per initial electron, when
the original budget pays for the initial photon energy. -/
def reduced (q : ℝ) := 50 - z.thermal 0 - q

theorem reduced_floor (cost : q ∈ Icc (0:ℝ) 0.1) : 0.584 < reduced z q := by
  unfold reduced
  linarith only [z.initial,cost.2]

/-- All charged and neutral kinetic energy in the homogeneous reference.
This quantity excludes the photon stock and outgoing thermal channels. -/
def material (t : ℝ) :=
  z.thermal t + (∫ p, kineticTest Collision.A p ∂z.helium t) +
    (∫ p, kineticTest Collision.N p ∂z.neutral t)

/-- Reference startup photon stock plus emitted radiation and cooling
to time t. A transfer model must account for this amount through its own
storage and net exports to replace this entry in the balance. -/
def channels (q t : ℝ) :=
  q + (∫ y in (0:ℝ)..t, z.control.B y) + (∫ y in (0:ℝ)..t, z.control.C y)

/-- The two conventions on every prefix of either reference trajectory.
The second identity keeps the entire original preparation loss. -/
theorem prefix_balance (ht : t ∈ Icc (0:ℝ) 10) (q : ℝ) :
    material z t + channels z q t + reduced z q = 50 + Rel.Q*z.s.burn t ∧
    material z t + channels z q t + (50 - z.thermal 0) = 50 + q + Rel.Q*z.s.burn t := by
  have e := (z.emissions ht).2.2.2
  unfold material channels reduced
  constructor <;> linarith only [e]

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
