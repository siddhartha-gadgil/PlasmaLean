/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridRestrict

/-! # A common pair of history and occupation measures on a set of observation times -/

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

/-- The same history law and marked occupation measure certify all
observation times in `S`. The first marginal bound concerns every
event, while the generator uses only observations through the earlier time. -/
structure Ledger (D : Set Space) (y : SI.System W) (i : Fin 4) (S : Set Stamp)
    (P : Measure Book) (Q : Measure Marked) : Prop where
  regular : Regular D
  start : first ∈ S
  finish : last ∈ S
  finite : IsFiniteMeasure P
  marked : IsFiniteMeasure Q
  inside : ∀ᵐ w ∂P, ∀ a, w a ∈ chamber D y i 0 10
  marginal : ∀ a ∈ S, P.map (fun w => w a) = snapshot D y i (instant a)
  joint : Q.map Prod.snd = occupied D y i 0 10
  pairs : ∀ a ∈ S, ∀ b ∈ S, a ≤ b →
    ∀ᵐ w ∂P, feasible (instant a) (instant b) (w a) (w b)
  budget : ∀ a ∈ S, ∀ b ∈ S, a ≤ b →
    (Q.restrict (during (instant a) (instant b))).map Prod.fst ≤
      ENNReal.ofReal (instant b - instant a) • P
  dynkin : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → ∀ u ∈ tests y i, ∀ w : BoundedContinuousFunction Book ℝ,
    (∫ z, w (through a z) * u.1 (z b) ∂P) - (∫ z, w (through a z) * u.1 (z a) ∂P) =
      ∫ z in during (instant a) (instant b), w (through a z.1) * u.2.1 z.2 ∂Q

/-- Every observation is bounded by the endpoint observations. -/
theorem first_le (a : Stamp) : first ≤ a := instant_le.mp (instant_first.symm ▸ a.property.1)

/-- Every observation is bounded above by the final observation. -/
theorem le_last (a : Stamp) : a ≤ last := instant_le.mp (instant_last.symm ▸ a.property.2)

/-- The full marked law of a schedule. -/
def fullSheet (F : Finset Stamp) (H : Measure (ℕ → State)) (L : ℕ → Kernel State State) :=
  sheet F H L (place F first) (place F last)

namespace Grid
variable (p : Grid D y i (schedule F) H K L)
include p

/-- Restriction of the full marked measure recovers the coarse window
between any ordered pair in the finite schedule. -/
theorem restrict_fullSheet (f : last ∈ F) (j : a ∈ F) (k : b ∈ F) (l : a ≤ b) :
    (fullSheet F H L).restrict (during (instant a) (instant b)) =
      sheet F H L (place F a) (place F b) := by
  rw [← schedule_place j,← schedule_place k]
  exact p.restrict_sheet F (place_le j (first_le a)) (place_le k l) (place_le f (le_last b))

/-- The elapsed-time bound pushes forward to all readout events. -/
theorem budget (f : last ∈ F) (j : a ∈ F) (k : b ∈ F) (l : a ≤ b) :
    ((fullSheet F H L).restrict (during (instant a) (instant b))).map Prod.fst ≤
      ENNReal.ofReal (instant b - instant a) • H.map (readBook F) := by
  rw [p.restrict_fullSheet f j k l,sheet,readMark_first,← schedule_place j,← schedule_place k,
    ← Measure.map_smul _ (readBook_cont F).measurable.aemeasurable]
  exact Measure.map_mono (p.between_first (place_le k l)) (readBook_cont F).measurable

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
