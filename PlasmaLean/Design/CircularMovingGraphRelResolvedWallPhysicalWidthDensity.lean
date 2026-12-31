/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthPulse
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftSharpVisits
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryThin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnFamily

/-! # Electron stock at fixed relative smoothing radius -/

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

/-- Electron inventory per cube of the length scale, written entirely
in the reference coordinates. The odd current part has zero integral. -/
def electrons (J : Gaps u) (x : Zone v.a c 1) (S : ℝ → Ray.MatrixField) (r : ℝ) :=
  ∫ z, (calibrated x).number (cold (fraction r (outsideRegion v) z))
    (J.pressure r z) (S r z)

theorem inventory (J : Gaps u) (x : Zone v.a c 1) (S : ℝ → Ray.MatrixField) (ε : ℝ)
    (pw : 0 < w) (pl : 0 < Λ) :
    inventorySize x J ε w Λ S = Λ^3 * electrons J x S (w/Λ) := by
  let g := fun z => (calibrated x).number (cold (fraction (w/Λ) (outsideRegion v) z))
    (J.pressure (w/Λ) z) (S (w/Λ) z)
  have e (z : Space) : (∫ p : Space, Matched.launch x (Spatial.chargeUnit ε)
      (J.state w Λ (S (w/Λ))) (z,2,p)) = g (Λ⁻¹ • z) := by
    obtain ⟨a,b⟩ := scalar_data J (T := S (w/Λ)) pl w z
    have j := Mollifier.range (div_pos pw pl) (outsideRegion v) (Λ⁻¹ • z)
    rw [launch_integral x _ _ ((cold_range j).1.trans_eq a.symm),a,b]
    rfl
  unfold inventorySize
  simp_rw [e]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g pl.le,smul_eq_mul,
    Mollifier.dimension]
  rfl

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
