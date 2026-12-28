/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbBurn
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds

/-! # Angular launch perturbations on the same equilibrium and winding -/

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

variable {τ b c ε : ℝ} (d : Device τ b)

/-- Control all sufficiently small anisotropic changes for ten seconds,
with the reference winding and both reaction cells already fixed. -/
def RobustBurn (d : Device τ b) : Prop :=
  ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9) (e : ℝ),
    Perturb.Burn x y d.v d.H e 10 (by norm_num)

theorem robust_burn (q : CompleteWall d.a pulsePermeability b d.v d.H) : d.RobustBurn := by
  obtain ⟨C,bd⟩ := d.cap
  obtain ⟨w,m,h,g,_⟩ := q
  exact fun {_} x y e => (w.2 x y e).robust (by norm_num) le_rfl d.wall bd m h g

end Device

/-- The nominal measured pulse and the robustness of kinetic continuation
share one reference device. The amplitude may depend on the chosen sensors.
No transport bound for a general perturbed profile is assumed here. -/
theorem ten_second_robust (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ d.RobustBurn := by
  obtain ⟨d,h⟩ := device_with_transport τ b pt pb
  exact ⟨d,d.ten_seconds,d.robust_burn h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
