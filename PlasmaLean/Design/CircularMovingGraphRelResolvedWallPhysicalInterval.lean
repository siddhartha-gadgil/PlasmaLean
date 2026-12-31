/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalSelectedInterval

/-! # Closing a kinetic error estimate on an arbitrary positive time interval -/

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

namespace Fast

theorem closed_interval {X : Species.Phase → ℝ} {A : Weight → ℝ → ℝ}
    (trial : Test χ) (p : 0 < τ₀) (l : τ₀ < 10)
    (i : Integrable X Species.ν) (m : MemLp X 2 Species.ν)
    (c : ∀ φ, Test φ → (∀ j, ContDiff ℝ 2 (φ j)) → ContinuousOn (A φ) (Icc 0 10))
    (a : ∀ᵐ t ∂volume.restrict (Ioo τ₀ (10 : ℝ)),
      ∃ f, Every.Slice X A t f ∧ Bound (f - eval χ t) η)
    {t : ℝ} (ht : t ∈ Icc τ₀ 10) :
    ∃ f, Every.Slice X A t f ∧ Bound (f - eval χ t) η := by
  have u : Mild.marked univ = univ := by ext; simp [Mild.marked]
  have h := selected_interval (η:=η) (X:=X) univ trial p l i m c
  simp only [u,indicator_univ] at h
  exact h a ht

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
