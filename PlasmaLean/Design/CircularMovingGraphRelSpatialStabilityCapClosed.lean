/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityEuler

/-! # A closed moving set of density, reactant and support constraints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Invariance


variable {A N L t : ℝ}

/-- The activation ceiling is imposed only on the two reactants.
All six components obey the moving density bound. -/
def Allowed (A N L t : ℝ) : Set Cell :=
  {u | Box (A+t*N) u ∧ Ceiling fuels A u ∧ confined L u}

theorem closed (A N L t : ℝ) : IsClosed (Allowed A N L t) := by
  apply isClosed_of_closure_subset
  intro v h
  obtain ⟨u,j,m⟩ := mem_closure_iff_seq_limit.mp h
  obtain ⟨g,_,k⟩ := (tendstoInMeasure_of_tendsto_Lp m).exists_seq_tendsto_ae
  have b (n) := (j (g n))
  refine ⟨?_,?_,?_⟩
  · filter_upwards [k,ae_all_iff.mpr (fun n => (b n).1)] with y a d
    exact isClosed_Icc.mem_of_tendsto a (Eventually.of_forall d)
  · filter_upwards [k,ae_all_iff.mpr (fun n => (b n).2.1)] with y a d hy
    exact isClosed_Icc.mem_of_tendsto a (Eventually.of_forall fun n => d n hy)
  filter_upwards [k,ae_all_iff.mpr (fun n => (b n).2.2)] with y a d hy
  exact tendsto_nhds_unique a (tendsto_const_nhds.congr (fun n => (d n hy).symm))

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
