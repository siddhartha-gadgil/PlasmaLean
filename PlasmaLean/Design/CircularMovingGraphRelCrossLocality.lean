/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossScale

/-! # The two limits only see a neighborhood of the boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


namespace Aperture

variable {D : Set Space} {C H r : ℝ} {v w : Space} {f : Space → ℝ}

variable {g : Space → ℝ} {U : Set Space}

/-- The extension of the fluence past the protected region can even
be nonmeasurable. All sufficiently small strips stay in that region. -/
theorem oneWay_congr (reg : Cuts.Regular D) (op : IsOpen U) (sub : frontier D ⊆ U)
    (e : EqOn f g U) (v : Space) (out : Bool) :
    oneWay D f v out = oneWay D g v out := by
  have comp := reg.bd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨δ,p,j⟩ := comp.exists_thickening_subset_open op sub
  have l : ∀ᶠ h in 𝓝[>] (0:ℝ), ‖h • v‖ < δ := by
    have c : Continuous (fun h : ℝ => ‖h • v‖) := by fun_prop
    exact ((c.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using p))
  apply liminf_congr
  filter_upwards [l] with h hh
  obtain ⟨a,b⟩ := near_strips (D:=D) hh
  have k : edge D out (h • v) ⊆ U := by
    cases out
    · exact b.trans j
    exact a.trans j
  exact congrArg (· / h) (setIntegral_congr_fun (edge_meas reg.op.measurableSet out _) (e.mono k))

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
