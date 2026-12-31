/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthCharge

/-! # Size and field limits for a funded pulse at fixed relative radius -/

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

open Spatial

/-- Exact length test with an externally specified bound in metres. -/
theorem Range.length_limit (g : Range b y W S δ) (i : r ∈ Ioc (0 : ℝ) δ) (B : ℝ) :
    (∃ w > (0 : ℝ), Supported b W S w (w / r) ∧ SI.light * (w / r) ≤ B) ↔
      metres J x ε r (S r) ≤ B := by
  constructor
  · rintro ⟨w,p,h,k⟩
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((g.pulse r i w p).mpr h) i.1.le) light_pos.le).trans k
  intro k
  have h := g.endpoint i
  exact ⟨_,h.1.1,h.2.1,k⟩

/-- A simultaneous upper bound on the magnetic unit and the size forces
a lower bound on their product independent of the permittivity. -/
theorem Range.product_limit (g : Range b y W S δ) (i : r ∈ Ioc (0 : ℝ) δ)
    (p : 0 < ε) (h : 0 < w) (a : Supported b W S w (w / r))
    {B R : ℝ} (k : magneticUnit ε ≤ B) (f : SI.light * (w / r) ≤ R) :
    Fusion.keV / (SI.light * 1.602176634e-19) * (threshold J x 1 r (S r) / r) ≤ B * R := by
  rw [← size_product J x p]
  have e := (g.length_limit i R).mp ⟨w,h,a,f⟩
  have m : 0 < magneticUnit ε := div_pos (electric_pos p) light_pos
  exact (mul_le_mul_of_nonneg_left e m.le).trans
    (mul_le_mul_of_nonneg_right k ((mul_pos light_pos (div_pos h i.1)).le.trans f))

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
