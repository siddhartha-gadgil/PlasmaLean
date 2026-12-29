/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenerator

/-! # Physical phase observations belong to the joint kinetic filtration -/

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

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

theorem archive_seen (r : Arc) (j : I) (w : ℝ) :
    Measurable[Tags.past Run j] (fun z => (frame r (z,w)).1) := by
  let : MeasurableSpace (Enlarged × Run) := Tags.past Run j
  have u : Measurable[Tags.past Run j] (Prod.snd : Enlarged × Run → Run) :=
    @measurable_snd _ _ (enlargedPast j) _
  exact choose_meas (f:=before r) (before_meas r) (Join.length_meas.comp u) u

theorem saved_read (r : Arc) (w : ℝ) (n : ℕ) {b : I} (l : b ≤ j) :
    Measurable[Tags.past Run j] (fun z =>
      let x := saved n (frame r (z,w))
      ((start x).1,x.2,current b.val x.1)) := by
  let : MeasurableSpace (Enlarged × Run) := Tags.past Run j
  have p := archive_seen r j w
  have m : Measurable (fun x : Arc => ((start x).1,x.2,current b.val x.1)) :=
    start_meas.fst.prodMk (measurable_snd.prodMk ((current_meas _).comp measurable_fst))
  have jn : Measurable (fun z : Enlarged × Run => (frame r (z,w)).1.2.2 n) := p.snd.snd.eval
  have a := m.comp jn
  have d := Tags.left Run j
  have k : Measurable[Tags.past Run j] (fun z => ((initialPhase z.1).1,w,current b.val z.1)) :=
    ((initialPhase_known j).fst.comp d).prodMk
      (measurable_const.prodMk ((seen_travel l).comp d))
  convert! Measurable.ite
    (measurableSet_lt (measurable_const (a:=n)) p.snd.fst) a k using 1
  funext z
  by_cases h : n < (frame r (z,w)).1.2.1 <;> simp [saved,h]
  exact ⟨rfl,rfl,rfl⟩
  exact fun _ => inferInstance

theorem inspect_readable (r : Arc) {b : I} (i : b < j)
    {A : Set State} (m : MeasurableSet A) :
    Readable r j {x | inspect b.val A x} := by
  refine ⟨inspect_causal i m,?_⟩
  intro w _
  change MeasurableSet[Tags.past Run j] {z | inspect b.val A (frame r (z,w))}
  unfold inspect
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  have z := saved_read r w n i.le
  exact (measurableSet_le measurable_const (archive_seen r j w).snd.fst).inter
    (((measurableSet_le z.fst measurable_const).inter
      (measurableSet_lt measurable_const z.snd.fst)).inter (z.snd.snd m))
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
