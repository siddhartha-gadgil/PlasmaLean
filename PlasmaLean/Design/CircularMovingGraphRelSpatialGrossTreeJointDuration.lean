/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLifetime

/-! # Brownian histories do not vanish at their own birth event -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}


variable {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}

/-- At a zero-duration interval the two frozen endpoint states would
coincide. The net signed source gives disjoint entry and exit signs. -/
theorem duration (d : Regular D) (p : Process D y i F) :
    ∀ᵐ z ∂F, 0 ≤ (entryState z).1 ∧
      (entryState z).1 < (exitState z).1 ∧ (exitState z).1 ≤ 10 := by
  filter_upwards [starts d p,finishes d p,p.histories] with z f g h
  have lo : 0 ≤ (entryState z).1 := f.elim (fun e => e.ge) (fun e => e.1.1.le)
  have hi : (exitState z).1 ≤ 10 := g.elim (fun e => e.le) (fun e => e.1.2.le)
  refine ⟨lo,lt_of_le_of_ne h.2.2.1 ?_,hi⟩
  intro eq
  have v : entryState z = exitState z :=
    (h.2.2.2.1 _ ⟨lo,le_rfl⟩).symm.trans (h.2.2.2.2.1 _ ⟨eq.ge,eq.le.trans hi⟩)
  rw [v] at f
  rcases f with l | l <;> rcases g with r | r
  · exact (by norm_num : (0:ℝ) ≠ 10) (l.symm.trans r)
  · exact r.1.1.ne l.symm
  · exact l.1.2.ne r
  · exact (not_lt_of_ge l.2.le) r.2

theorem birth_contact (d : Regular D) (p : WeakSDE D y i F U) :
    ∀ᵐ z ∂started F, 0 < (entryState z.1).1 ∧
      (entryState z.1).1 < (exitState z.1).1 ∧ (exitState z.1).1 ≤ 10 ∧
      travel z.1 (entryState z.1).1 = entryState z.1 := by
  have e := (duration d p.toProcess).and p.toProcess.histories
  rw [← p.projection] at e
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
    (entry_meas.comp measurable_fst).fst),
    ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable e)] with z m h
  exact ⟨m,h.1.2.1,h.1.2.2,h.2.2.2.2.1 _ ⟨h.1.1,le_rfl⟩⟩

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
