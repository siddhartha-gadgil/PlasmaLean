/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRevealStart

/-! # Projecting an event observable at launch to the segment law -/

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

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


open Stochastic

namespace Launch

variable {Y : Type} [m : MeasurableSpace Y]
    {K : Kernel State Y} [IsMarkovKernel K] {t v : I} {μ : Measure Piece}
    {f : Piece → ℝ} {E : Set (Y × Piece)} {Q : Measure (Y × Piece)}


def roll (μ : Measure Piece) (K : Kernel State Y) : Measure (Y × Piece) :=
  (μ ⊗ₘ K.comap Renewal.launch launch_meas).map Prod.swap

def likelihood (K : Kernel State Y) (t : I) (E : Set (Y × Piece)) (z : Piece) :=
  K (previousPhase t z) ((fun a => (a,z)) ⁻¹' E)

theorem likelihood_meas (K : Kernel State Y) [IsMarkovKernel K] (h : Knows t E) :
    Measurable[Renewal.past t] (likelihood K t E) := by
  have a : @Measurable (Piece × Y) (Y × Piece) ((Renewal.past t).prod m)
      (m.prod (Renewal.past t)) Prod.swap :=
    @measurable_swap _ _ (Renewal.past t) m
  exact Kernel.measurable_kernel_prodMk_left
    (κ:=K.comap (previousPhase t) (previousPhase_meas t)) (a h.meas)

theorem likelihood_bound (K : Kernel State Y) [IsMarkovKernel K] (z : Piece) :
    likelihood K t E z ≤ 1 := prob_le_one

theorem project [IsFiniteMeasure μ] (h : Knows t E) :
    ((roll μ K).restrict E).map Prod.snd =
      (μ.restrict (begun t)).withDensity (likelihood K t E) := by
  ext T l
  have j := (measurable_snd l).inter h.full
  rw [Measure.map_apply measurable_snd l,Measure.restrict_apply (measurable_snd l),
    roll,Measure.map_apply measurable_swap j,Measure.compProd_apply (measurable_swap j),
    withDensity_apply _ l,Measure.restrict_restrict l,
    ← lintegral_indicator (l.inter (begun_seen t).meas)]
  apply lintegral_congr
  intro z
  by_cases e : z ∈ T ∩ begun t
  · rw [indicator_of_mem e,likelihood,previousPhase_eq e.2]
    change K (Renewal.launch z) {a | z ∈ T ∧ (a,z) ∈ E} = _
    simp [e.1,preimage]
  rw [indicator_of_notMem e]
  change K (Renewal.launch z) {a | z ∈ T ∧ (a,z) ∈ E} = 0
  have p : {a | z ∈ T ∧ (a,z) ∈ E} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ k => e ⟨k.1,h.active _ k.2⟩
  rw [p,measure_empty]

end Launch

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
