/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityBurn

/-! # Neutral nonlinear continuation on the measured device -/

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


namespace Device

variable {τ b : ℝ} (d : Device τ b)

/-- A relative ball around each launch, intersected with local charge
neutrality. These new solutions can change pressure and density. -/
def NeutralBurn (d : Device τ b) : Prop :=
  ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9) (e : ℝ),
    Stability.Burn x y d.v d.H e 10 (by norm_num)

/-- In particular this applies to the device in the measured pulse
theorem. Its gain threshold still concerns the measured family. -/
theorem neutral_burn (q : CompleteWall d.a pulsePermeability b d.v d.H) : d.NeutralBurn := by
  obtain ⟨C,bd⟩ := d.cap
  obtain ⟨w,m,h,g,_⟩ := q
  exact fun {_} x y e => (w.2 x y e).neutral (by norm_num) le_rfl d.wall bd m h g

end Device

/-- A single geometry supports the operating witness and the enlarged
continuation class. Only the latter is asserted for arbitrary neutral data. -/
theorem ten_second_neutral (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ d.NeutralBurn := by
  obtain ⟨d,h⟩ := device_with_transport τ b pt pb
  exact ⟨d,d.ten_seconds,d.neutral_burn h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
