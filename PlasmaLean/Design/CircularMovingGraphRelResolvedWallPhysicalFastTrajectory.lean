/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCauchy

/-! # The spatially resolved isotropic limit -/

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

def Populated (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) : Prop :=
  ∀ᶠ α : Fin 6 → ℝ in atTop, Nonempty (d.Evolution L hi α)

theorem LocalError.trial (a : LocalError d L hi η χ) : RadialTrial χ :=
  a.choose

/-- The limiting phase density is continuous up to the relaxed initial
state. Every momentum rotation leaves it unchanged in L². Both the
initial discrepancy and the full local reaction residual go to zero
for smooth radial approximants of this same path. -/
structure Isotropic (d : Loaded b W S w Λ) (L : ℝ) {F : ℝ}
    (hi : Rel.Collision.A+7000 ≤ F) (Y : ℝ → RelJump.Square) : Prop where
  continuous : ContinuousOn Y (Icc (0:ℝ) 10)
  initial : ⇑(Y 0) =ᵐ[Species.ν] radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))
  radial : ∀ t ∈ Icc (0:ℝ) 10, ∀ A : Space ≃ₗᵢ[ℝ] Space,
    ∀ᵐ z ∂Species.ν, Y t (z.1,z.2.1,A z.2.2) = Y t z
  approximate : ∀ η > (0:ℝ), ∃ χ, LocalError d L hi η χ ∧
    ∀ t ∈ Icc (0:ℝ) 10, Bound (⇑(Y t) - eval χ t) η

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
