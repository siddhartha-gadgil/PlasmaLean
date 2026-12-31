/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthDensity

/-! # Static volume factors in the two tests -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

def innerCell (v : Device τ β) (W : Set Space) := Wᶜ ∩ core v.v.R v.v.z

def ringCell (v : Device τ β) (W : Set Space) :=
  Wᶜ ∩ (core v.v.S v.v.w \ core v.v.R v.v.z)

theorem regions (v : Device τ β) (pl : 0 < Λ) (m : MeasurableSet W) :
    volume.real ((expand Λ W)ᶜ ∩ scaledInner v.v Λ) = Λ^3 * volume.real (innerCell v W) ∧
    volume.real ((expand Λ W)ᶜ ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ)) =
      Λ^3 * volume.real (ringCell v W) :=
  ⟨Dilation.volume_scale pl (m.compl.inter v.v.dom.oi.measurableSet),
    Dilation.volume_scale pl
      (m.compl.inter (v.v.dom.oo.measurableSet.diff v.v.dom.oi.measurableSet))⟩

def regularStock (v : Device τ β) (W : Set Space) :=
  volume.real (innerCell v W) + 0.9 * volume.real (ringCell v W)

def regularYield (x : Zone v.a c 1) (y : Zone v.a c 0.9) (W : Set Space) :=
  volume.real (innerCell v W) * x.s.burn 10 +
  volume.real (ringCell v W) * (0.9 * y.s.burn 10)

theorem normalize (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (pl : 0 < Λ) (m : MeasurableSet W) :
    referenceStock v Λ (expand Λ W)ᶜ = Λ^3 * regularStock v W ∧
    referenceYield x y Λ (expand Λ W)ᶜ 10 = Λ^3 * regularYield x y W := by
  obtain ⟨a,b⟩ := regions v pl m
  unfold referenceStock referenceYield regularStock regularYield
  rw [a,b]
  constructor <;> ring

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
