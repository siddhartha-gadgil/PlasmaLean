/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthThin

/-! # Small collars meeting both tests down to the exact threshold -/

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

theorem collars (J : Gaps u) (x : Zone v.a c 1) (y : Zone v.a c 0.9) :
    ∃ ρ > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) ρ, ∃ M S, ∀ ε > (0 : ℝ),
    ∃ b : Family J x (Spatial.chargeUnit ε) M 10, ∃ δ,
      Prepared b y (thickening s (faces v)) S δ := by
  obtain ⟨C,p,k⟩ := number_cap J x
  obtain ⟨a,g,l⟩ := small_rim x y p
  obtain ⟨z,h,j⟩ := Charged.thin v p
  refine ⟨min a z,lt_min g h,?_⟩
  intro s e
  obtain ⟨i,t⟩ := le_min_iff.mp e.2
  have b := (LaunchStress.faces_compact v).isBounded.thickening (δ := s)
  exact prepare J isOpen_thickening (self_subset_thickening e.1 _) b k (l s ⟨e.1,i⟩)
    ((j s ⟨e.1,t⟩).weighted b)

theorem Prepared.equiv (g : Prepared b y W S δ) (m : MeasurableSet W)
    (hr : r ∈ Ioc (0 : ℝ) δ) (pw : 0 < w) :
    threshold J x (Spatial.chargeUnit ε) r (S r) ≤ w ↔
      ∃ d : Loaded b W S w (w / r), Surplus d y ∧ WeightedReserve d := by
  constructor
  · intro h
    obtain ⟨d⟩ := (g.2.2.1.iff hr pw).mpr h
    exact ⟨d,(tests d hr.1 y m).mpr (g.2.2.2 r hr)⟩
  exact fun ⟨d,_⟩ => (g.2.2.1.iff hr pw).mp ⟨d⟩

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
