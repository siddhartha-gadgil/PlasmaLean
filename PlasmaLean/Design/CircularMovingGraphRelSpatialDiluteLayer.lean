/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePulses
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteProtected
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarTubeSupport

/-! # A fixed exceptional region of arbitrarily small relative volume -/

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


variable {τ b a Λ D η : ℝ} (d : Device τ b)

/-- An exceptional set chosen independently of time, observation or
particle. In physical coordinates the collar thickness grows with a². -/
def layer (a D : ℝ) : Set Space :=
  region (a^2) (MeteredRun.collar d.v D (SI.light*23))

theorem positive_vessel : 0 < volume.real d.W := by
  have j : d.W.Nonempty :=
    ⟨_,d.wall.gap (subset_closure (d.v.dom.nested d.wall.pressure.2.1))⟩
  exact ENNReal.toReal_pos (d.wall.wall.op.measure_pos volume j).ne'
    (d.wall.wall.cp.isBounded.subset subset_closure).measure_lt_top.ne

theorem vessel_size (pa : 0 < a) (pd : 0 < D) :
    volume.real (region (a^2) (region D d.W)) = (a^2)^3 * (D^3 * volume.real d.W) := by
  have m : MeasurableSet d.W := d.wall.wall.op.measurableSet
  rw [size (sq_pos_of_pos pa) (show MeasurableSet (region D d.W) from m.preimage (back_meas D)),
    size pd m]

theorem layer_small (p : 0 < η) :
    ∀ᶠ D in atTop, ∀ a : ℝ, 0 < a →
      volume.real (layer d a D) < η * volume.real (region (a^2) (region D d.W)) := by
  have l := light_pos
  obtain ⟨M,_,h⟩ := Conduction.PlanarResponse.Opening.collar_volume d
    (show 0 ≤ SI.light*23 by positivity)
  have b := mul_pos p (positive_vessel d)
  filter_upwards [h,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (M/(η*volume.real d.W))]
    with D e pd q a pa
  rw [layer,size (sq_pos_of_pos pa) (collar_compact d.v pd _).measurableSet,
    vessel_size d pa pd]
  have r := mul_lt_mul_of_pos_left ((div_lt_iff₀ b).mp q) (sq_pos_of_pos pd)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (a^2)^3)) ?_
  exact (mul_lt_mul_of_pos_left r (by positivity : 0 < (a^2)^3)).trans_eq (by ring)

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
