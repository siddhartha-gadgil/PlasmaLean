/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartChain

/-! # A visit recorded together with all earlier segments -/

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


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

/-- Initial phase, number of previous segments, previous segments in
chronological order. All unobserved slots are filled with a fixed arc. -/
abbrev Archive := State × ℕ × (ℕ → Arc)
abbrev Visit := Archive × Arc

def before (r : Arc) (n : ℕ) (h : Run) : Archive :=
  (Join.origin h,n,fun k => if k < n then Join.entry h k else r)

def atVisit (r : Arc) (n : ℕ) (h : Run) : Visit := (before r n h,Join.entry h n)

def atDraw (r : Arc) (p : Trial) : Visit := (before r (Join.length p.1) p.1,p.2.1)

def atEnd (r : Arc) (h : Run) : Visit := atVisit r (Join.length h - 1) h

theorem before_meas (r : Arc) (n : ℕ) : Measurable (before r n) := by
  apply Join.origin_meas.prodMk
  apply measurable_const.prodMk
  apply Measurable.of_eval
  intro k
  exact Measurable.ite (.const _) (Join.entry_meas k) measurable_const

theorem visit_meas (r : Arc) (n : ℕ) : Measurable (atVisit r n) :=
  (before_meas r n).prodMk (Join.entry_meas n)

theorem draw_meas (r : Arc) : Measurable (atDraw r) :=
  (choose_meas (f:=before r) (before_meas r)
    (Join.length_meas.comp measurable_fst) measurable_fst).prodMk measurable_snd.fst

theorem end_meas (r : Arc) : Measurable (atEnd r) :=
  choose_meas (f:=atVisit r) (visit_meas r)
    (Join.length_meas.sub measurable_const) measurable_id

theorem before_extend (r : Arc) (p : Trial) {n : ℕ} (h : n ≤ Join.length p.1) :
    before r n (Join.extend state p) = before r n p.1 := by
  unfold before
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  dsimp only
  split
  · exact Join.entry_old state p (by omega)
  · rfl

theorem visit_old (r : Arc) (p : Trial) {n : ℕ} (h : n < Join.length p.1) :
    atVisit r n (Join.extend state p) = atVisit r n p.1 := by
  rw [atVisit,atVisit,before_extend r p h.le,Join.entry_old state p h]

theorem visit_new (r : Arc) (p : Trial) :
    atVisit r (Join.length p.1) (Join.extend state p) = atDraw r p := by
  rw [atVisit,before_extend r p le_rfl,Join.entry_new]
  rfl

theorem end_extend (r : Arc) : atEnd r ∘ Join.extend state = atDraw r :=
  funext (visit_new r)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
