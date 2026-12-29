/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartNoAtoms

/-! # Every time slice has exactly the prescribed physical distribution -/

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

def atTime (t : ℝ) (h : Run) := phase h t

theorem atTime_meas (t : ℝ) : Measurable (atTime t) :=
  phase_meas.comp measurable_prodMk_right

theorem Coherent.live_iff (c : Coherent h₀) (l : n < Join.length h₀) :
    Join.entry h₀ n ∈ underway t ↔ Live h₀ t n := by
  change t ∈ Ico (start (Join.entry h₀ n)).1 (Join.entry h₀ n).2 ↔ n < Join.length h₀ ∧ _
  rw [c.left l,c.right l,and_iff_right l]

theorem Coherent.one_phase (c : Coherent h₀) (t : ℝ) (g : State → ℝ≥0∞) :
    total ((underway t).indicator (fun x => g (current t x.1))) h₀ =
      (aliveAt t).indicator (fun h => g (atTime t h)) h₀ := by
  by_cases j : h₀ ∈ aliveAt t
  · obtain ⟨n,l⟩ := c.locate j
    rw [indicator_of_mem j,total_one h₀ l.1,indicator_of_mem ((c.live_iff l.1).mpr l),
      atTime,c.phase_live l]
    intro m d k
    exact indicator_of_notMem (fun h => k (c.unique ((c.live_iff d).mp h) l)) _
  rw [indicator_of_notMem j]
  apply total_zero
  intro m d
  exact indicator_of_notMem (fun h => j (c.when_live ((c.live_iff d).mp h))) _

theorem Complete.before_sample (q : Complete D y i a J F U r Q)
    (j : t ∈ I) (b : t < 10) :
    (Q.restrict (inFlight t)).map (atTime t) = sample D y i t := by
  have p := q.excursions
  rw [← p.active t j,Measure.restrict_congr_set (q.alive b),
    Measure.restrict_congr_set (p.underway b)]
  ext V m
  let g := V.indicator (1 : State → ℝ≥0∞)
  have k : Measurable g := measurable_const.indicator m
  rw [← lintegral_indicator_one m,← lintegral_indicator_one (μ:=Measure.map _ _) m,
    lintegral_map k (atTime_meas t),lintegral_map k ((current_meas t).comp measurable_fst),
    ← lintegral_indicator (aliveAt_meas t),← lintegral_indicator (underway_meas t)]
  have l : Measurable (fun x : Arc => g (current t x.1)) := k.comp ((current_meas t).comp measurable_fst)
  exact ((q.total_eq (l.indicator (underway_meas t))).symm.trans
    (lintegral_congr_ae (q.coherent.mono fun _ c => c.one_phase t g))).symm

theorem Complete.active (q : Complete D y i a J F U r Q) (j : t ∈ I) :
    (Q.restrict (inFlight t)).map (atTime t) = sample D y i t := by
  rcases j.2.lt_or_eq with k|k
  · exact q.before_sample j k
  subst t
  have l : inFlight 10 =ᵐ[Q] {h | finish h = 10} := by
    filter_upwards [q.coherent] with h c
    have z := c.interval
    exact ⟨fun k => le_antisymm z.2.2 k.2,
      fun k => ⟨z.2.1.le.trans z.2.2,le_of_eq (Eq.symm k)⟩⟩
  rw [Measure.restrict_congr_set l,← q.surviving]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae q.coherent] with h c
  exact phase_after c.interval.2.2 c
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
