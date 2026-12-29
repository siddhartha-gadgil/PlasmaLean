/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointBirthLaw

/-! # An empty cell forces the corresponding daughter slot to vanish -/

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

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {P : Parameters} {b : Calibrated} {M L R : ℝ} {W : Set Space}
    {w : ℝ → Space → Mild.Cell} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {g : Fin 6 → Spacetime → Space → ℝ} {G : Total}
    {A : PhaseMoment.Field Space} {i : Fin 6} {α q : Fin 6 → ℝ}


theorem Daughter.clear {u : Cuts.Capped W} {κ : ℝ} (h : Daughter u b P w i A κ) : Clear u w := by
  intro t x e
  have c := h.phase t x
  rw [e] at c
  have v := Rel.Kernel.Local.Reaction.species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae c,ae_restrict_of_ae v]
    with p hp k j
  rw [indicator_of_mem hp,j] at k
  simpa using k.symm

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
