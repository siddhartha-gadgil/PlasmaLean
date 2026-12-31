/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftContact

/-! # A compact smooth probe of an internal surface -/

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
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l C : ℝ}
    {Q : Fin 4 → Measure Book}

variable {A R : Set Space}

/-- SI observation domain restricted to unchanged gas in the prepared launch. -/
def gas (b : Family J x (Spatial.chargeUnit ε) M 10) (W : Set Space) (Λ : ℝ) :=
  domain b.R Λ ∩ {z : Space | SI.light⁻¹ • z ∈ (expand Λ W)ᶜ ∩ scaledOuter v.v Λ}

/-- A regular point in the gas with a smooth defining function and a local
buffer in which reaching its zero level certifies a visit to the target. -/
structure Local (U G : Set Space) where
  φ : Space → ℝ
  ζ : Space → ℝ
  smooth : ContDiff ℝ ∞ φ
  cut : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport φ
  support : HasCompactSupport ζ
  range : ∀ z, ζ z ∈ Icc (0 : ℝ) 1
  origin : Space
  one : ∀ᶠ z in 𝓝 origin, ζ z = 1
  zero : φ origin = 0
  regular : gradient φ origin ≠ 0
  inside : origin ∈ interior G
  σ : ℝ
  positive : 0 < σ
  near : ∀ z ∈ tsupport ζ, ∀ y : Space, dist y z ≤ 2 * σ → φ y = 0 → y ∈ U
  strip : ∃ C > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    volume.real (tsupport ζ ∩ {z | |φ z| ≤ δ}) ≤ C * δ

end Shift
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
