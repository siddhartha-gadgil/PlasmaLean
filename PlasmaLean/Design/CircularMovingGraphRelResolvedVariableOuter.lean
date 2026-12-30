/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableInner

/-! # True exterior SI reference for the unprotected outer pressure interface -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
namespace Interface
open InnerProductSpace
variable {O V : Set Space} {b : Dilute.FirstFlux.Surface O}
    {d : Space → ℝ} {x y n : Space} {R K δ : ℝ}

variable {τ β ε : ℝ} {v : Device τ β} {u : Traces v}

def outerReference (v : Device τ β) (ε : ℝ) := magneticUnit ε • (v.H + v.v.correction.Y)

/-- The field on the vacuum side is the physical winding plus the
exterior correction. It is evaluated on both sides when used as a
reference, with the initial discrepancy charged on the thin strip. -/
theorem outer (u : Traces v) (p : 0 < ε) :
    ∃ k : Collar (outerReference v ε), ∃ H,
      Located k (interior v.K) (frontier (outsideRegion v)) H ∧ k.h = scaledLevel u.g := by
  obtain ⟨Ω,vac,sub,eq⟩ := v.wall.pressure.2.2.1
  have j : frontier (outsideRegion v) ⊆ interior v.K :=
    frontier_subset_closure.trans v.v.inside
  have m : ContDiffOn ℝ 1 v.H (interior v.K) :=
    (vac.contDiffOn.of_le (by norm_num)).mono (interior_subset.trans sub)
  have e : (outerFace v).F = Forms.torusMap v.v.S v.v.w := v.wall.last
  have c : ContDiff ℝ 9 (outerFace v).F := v.wall.reg.point_smooth v.o
  have t (q : Plane) : (v.H + v.v.correction.Y) (Forms.torusMap v.v.S v.v.w q) = v.l • v.F q := by
    have b := v.v.trace₄ q
    have ev (x : ↥v.K) : jetValue v.j x = v.H x := by rw [eq,jetValue_vacuum vac sub]
    rw [ev] at b
    exact b
  refine locate u.last isOpen_interior j
    (contDiffOn_const.smul (m.add v.v.correction.cy.contDiffOn)) ?_ (tangent u.last c ?_)
  · rw [u.last.front,e]
    rintro _ ⟨q,rfl⟩
    rw [outerReference,Pi.smul_apply,t]
    have h := v.wall.pressure.1
    have a := pulsePermeability_pos
    have b : 0 < (461426.870592:ℝ)-0 := by norm_num
    exact smul_ne_zero (magnetic_positive p).ne' (smul_ne_zero h.ne'
      (jump (by positivity) (v.wall.pressure.2.2.2.2 q)))
  intro q
  rw [e,t]
  exact v.v.tangent₄ q

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
