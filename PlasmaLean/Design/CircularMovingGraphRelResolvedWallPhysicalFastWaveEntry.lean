/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveClearing
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerCurrent

/-! # Fixed-scale current at release without causal clearance -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

def entry (d : Loaded b W S w Λ) := (launch_graph d).choose

theorem entry_ae (d : Loaded b W S w Λ) :
    ∀ᵐ z, entry d z = injection (fieldCurl (Traces.physical v w Λ) z) :=
  (launch_graph d).choose_spec.2

theorem present (d : Loaded b W S w Λ) :
    ∀ᵐ z, entry d z =
      Species.current masses (charges (chargeUnit ε)) masses_pos d.profile.data.total z := by
  filter_upwards [entry_ae d,Gaps.maxwell d.width d.length d.profile.data] with z p q
  exact p.trans q.2.symm

theorem hold (d : Loaded b W S w Λ) (ht : 0 ≤ t) :
    forced (field v d.width d.length) (fun _ => -entry d) t = field v d.width d.length :=
  Onset.stationary (d.initial.field.of_le (by norm_num))
    (field_ae v d.width d.length) (entry_ae d) ht

theorem margin (h : b.Q ≤ L) : b.Rₘ ≤ L := by
  obtain ⟨_,u,_,_,_,_,_,z,_⟩ := b.compatible
  exact u.trans (z.trans h)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
