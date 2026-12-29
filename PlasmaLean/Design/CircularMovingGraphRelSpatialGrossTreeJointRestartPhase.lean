/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartLocate

/-! # The physical phase and instantaneous rate along the joined trajectory -/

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

/-- The position and momentum are clamped to their endpoints outside
the lifetime. Within the lifetime use the agreed right-hand phase at
each auxiliary restart. -/
def phase (h : Run) (t : ℝ) :=
  if t < birth h then Join.origin h else if finish h ≤ t then h.1
  else current t (Join.entry h (locateAt (h,t))).1

theorem phase_meas : Measurable (Function.uncurry phase) := by
  have k : Measurable (fun p : Run × ℝ => Join.entry p.1 (locateAt p)) :=
    choose_meas (f:=fun n h => Join.entry h n) Join.entry_meas locateAt_meas measurable_fst
  apply Measurable.ite (measurableSet_lt measurable_snd (birth_meas.comp measurable_fst))
    (Join.origin_meas.comp measurable_fst)
  apply Measurable.ite (measurableSet_le (finish_meas.comp measurable_fst) measurable_snd)
    measurable_fst.fst
  exact recovered_meas.comp (k.fst.fst.prodMk measurable_snd)

theorem Coherent.phase_live (c : Coherent h₀) (l : Live h₀ t n) :
    phase h₀ t = current t (Join.entry h₀ n).1 := by
  have e := c.when_live l
  rw [phase,ite_eq_right e.1.not_gt,ite_eq_right e.2.not_ge,c.locate_eq l]

theorem phase_after (l : finish h₀ ≤ t) (c : Coherent h₀) : phase h₀ t = h₀.1 := by
  rw [phase,ite_eq_right (c.interval.2.1.le.trans l).not_gt,ite_eq_left l]

def intensity (a : State → ℝ) (h : Run) (t : ℝ) :=
  (Ico (birth h) (finish h)).indicator (fun u => ENNReal.ofReal (a (phase h u))) t

theorem intensity_meas (m : Measurable a) :
    Measurable (Function.uncurry (intensity a)) := by
  let E := {p : Run × ℝ | p.2 ∈ Ico (birth p.1) (finish p.1)}
  have j : MeasurableSet E :=
    (measurableSet_le (birth_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (finish_meas.comp measurable_fst))
  exact (m.comp phase_meas).ennreal_ofReal.indicator j

theorem Coherent.intensity_live (c : Coherent h₀) (l : Live h₀ t n) (a : State → ℝ) :
    intensity a h₀ t = atRisk a (Join.entry h₀ n) t := by
  have j : Join.entry h₀ n ∈ running t := by
    change (start (Join.entry h₀ n)).1 ≤ t ∧ t ≤ (Join.entry h₀ n).2
    rw [c.left l.1,c.right l.1]
    exact ⟨l.2.1,l.2.2.le⟩
  rw [intensity,indicator_of_mem (c.when_live l),c.phase_live l,atRisk,ite_eq_left j]
  rfl
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
