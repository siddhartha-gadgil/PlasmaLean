/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridDetermination

/-! # Exact measured phase marginals at all real instants -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The Borel evaluation of the continuous trajectory at every real
time has exactly the measured augmented phase law, with no exceptional
set of times. -/
theorem real_snapshot (r : KineticBalance D y i R) (h : t ∈ I) :
    P.map (fun z => travel z t) = snapshot D y i t := by
  have := p.finite
  have := snapshot_finite p.regular y i t
  have m : Measurable (fun z : Book => travel z t) := recovered_meas.comp measurable_prodMk_right
  have k := compact p.regular y i 0 10
  have e : ∀ᵐ x ∂P.map (fun z => travel z t), x ∈ chamber D y i 0 10 :=
    (ae_map_iff m.aemeasurable k.measurableSet).mpr (p.real_support.mono fun _ v => v.1 t h)
  apply jet_ext (y:=y) (i:=i) k e (snapshot_inside p.regular y i h)
    (fun _ v => (p.regularity v).1)
  intro u j
  rw [integral_map m.aemeasurable (p.regularity j).1.aestronglyMeasurable]
  exact p.snapshot_test r h j

/-- Selecting the active phases gives precisely the measured species
slice, including the two endpoint observations. -/
theorem real_active (r : KineticBalance D y i R) (h : t ∈ I) :
    (P.map (fun z => travel z t)).restrict {x | x.1 = t} = sample D y i t := by
  rw [p.real_snapshot r h,snapshot_active p.regular]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
