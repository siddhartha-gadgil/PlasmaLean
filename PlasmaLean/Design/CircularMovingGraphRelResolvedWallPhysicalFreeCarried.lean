/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeEntries
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalTotal

/-! # Common chamber cap and carried first-contact energy -/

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

variable {K : ℝ} {d : Loaded b W S w Λ}
    {D U : Set Space} {i : Fin 4} {E P : Measure Book}

namespace Physical
variable (r : Physical d L hi α K)

theorem incoming_cap (hl : b.Q ≤ L) (D : Set Space) (i : Fin 4) :
    ∀ᵐ z ∂incoming D r.system i 0 10, ‖z.2.2‖ ≤ L := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := b.compatible
  have z : WallTail.radius i ≤ 215000 := by
    fin_cases i <;> norm_num [WallTail.radius]
  exact (r.entry D i).mono fun _ j => j.trans
    (z.trans ((le_max_left _ _).trans (h.trans hl)))

variable {Q : Fin 4 → Measure Book}

theorem carried (hl : b.Q ≤ L) (reg : Cuts.Regular D)
    (q : ∀ i, Process D r.system i (Q i)) (o : IsClosed U) :
    WallArrival.specific Q U (count x J ε w Λ S) ≤
      Fusion.keV * L * impact Q U (count x J ε w Λ S) := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := b.compatible
  have z : (0:ℝ) ≤ L :=
    (show (0:ℝ) ≤ 215000 by norm_num).trans ((le_max_left _ _).trans (h.trans hl))
  exact WallArrival.specific_le r.count_pos.le q reg (r.occupied_support reg)
    (r.incoming_cap hl D) o z

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
