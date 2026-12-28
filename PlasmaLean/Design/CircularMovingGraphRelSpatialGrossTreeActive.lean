/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeHeld

/-! # The limit retains every time slice of the physical pulse -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}

variable [L.NeBot]

theorem Sequence.active (p : Sequence a D y i h N L Q) (ht : t ∈ I)
    {A : Set Space} (m : MeasurableSet A) :
    (Q : Measure Code) (sight token t A) = Clock.stock D ((y.u i).moment h) t A := by
  have k := (p.prepared 0).toBasic
  have b := p.map (whereAt_cont t) (fun n => same_site (p.prepared n).toBasic k ht)
  have e := congrArg (fun u : Measure Space => u A) b
  simp only [held p.causal t m,held k.paths t m,k.active _ ht _ m,
    p.starts,p.ends,← k.starts,← k.ends] at e
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp
    ((ENNReal.add_left_inj (measure_ne_top _ _)).mp e)

abbrev Path (D : Set Space) := ↥(allowed D)

def law (D : Set Space) (μ : Measure Code) :=
  μ.comap (Subtype.val : Tree.Path D → Code)

def birth (u : Tree.Path D) := beginAt u.val

def death (u : Tree.Path D) := endAt u.val

def walk (u : Tree.Path D) := (path u.val : ℝ → Space)

omit [L.NeBot] in
theorem Sequence.recover (p : Sequence a D y i h N L Q) :
    (Tree.law D Q).map Subtype.val = (Q : Measure Code) := by
  have k : MeasurableSet (allowed D) := Splice.causal_closed.measurableSet
  rw [Tree.law,(MeasurableEmbedding.subtypeVal k).map_comap,Subtype.range_val]
  exact Measure.restrict_eq_self_of_ae_mem (p.causal.mono fun _ j => Splice.causal_iff.mpr j)

omit [L.NeBot] in
theorem Sequence.finite (p : Sequence a D y i h N L Q) : IsFiniteMeasure (Tree.law D Q) := by
  constructor
  have b := measure_lt_top (Q : Measure Code) univ
  rw [← p.recover,Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ] at b
  exact b

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
