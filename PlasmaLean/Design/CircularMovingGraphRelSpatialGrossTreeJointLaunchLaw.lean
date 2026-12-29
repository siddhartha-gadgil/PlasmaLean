/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLaunchNormal

/-! # Restarted generator and physical tests on all reaction histories -/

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


/-- The earlier histories are known in full when observing the launched
segment. The end of that segment remains censored at the observation
time. Neither its future nor the later conversion mark is supplied. -/
structure Law (y : SI.System W) (i : Fin 4) (U : Fin 3 → I → Enlarged → ℝ)
    (Q : Measure (Y × Piece)) : Prop where
  gaussian : ∀ t v : I, ∀ e : t ≤ v, ∀ E, Knows t E →
    (Q.restrict E).map (Levy.increment U t v ∘ Prod.fst ∘ Prod.snd) =
      Q E • Levy.normal e
  tests : ∀ u ∈ Kinetic.tests y i, ∀ t v : I, t ≤ v → ∀ E, Knows t E →
    Centered Q E (changeOn (compensatedAt u) t v)
  physical : ∀ j : Fin 3, ∀ t v : I, t ≤ v → ∀ E, Knows t E →
    Centered Q E (stoppedNoise y i j t v) ∧ Centered Q E (residualMotion y i j t v)

theorem conditional [IsFiniteMeasure μ] (p : WeakSDE D y i F U)
    (h : Restarted y i U μ) : Law y i U (roll μ K) := by
  have d : Levy.Standard (enlargedLaw F) enlargedPast U := p.driver
  exact ⟨fun _ _ e _ a => fresh d h.gaussian e a,
    fun u k _ _ e _ a => centered a (h.tests u k _ _ e),
    fun j _ _ e _ a => ⟨centered a fun _ c => (h.physical j _ _ e _ c).1,
      centered a fun _ c => (h.physical j _ _ e _ c).2⟩⟩

end Launch

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
