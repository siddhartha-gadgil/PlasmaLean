/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartShared

/-! # Forgetting the auxiliary excursions and observing only actual phases -/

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

variable {g : State → ℝ} {H : Measure Run}

/-- Countably many samples of the completed clamped trajectory.
The marks, subdivision and auxiliary Brownian coordinates are forgotten. -/
def project (h : Run) : Book := fun x => phase h (instant x)

theorem project_meas : Measurable project :=
  Measurable.of_eval fun _ => atTime_meas _

theorem Dynamics.project_travel (d : Dynamics D y i h₀) (b : t ∈ I) :
    travel (project h₀) t = phase h₀ t := by
  have m := d.full_continuous.continuousAt.tendsto.comp (approach_time b)
  exact m.limUnder_eq

theorem Dynamics.project_first (d : Dynamics D y i h₀) : project h₀ first = Join.origin h₀ := by
  rw [project,instant_first,d.phase_before d.interval.1.le]

theorem Dynamics.project_last (d : Dynamics D y i h₀) : project h₀ last = h₀.1 := by
  rw [project,instant_last,phase_after d.interval.2.2 d.toCoherent]

theorem Complete.sample_known (q : Complete D y i a J F U r Q) {x : Stamp}
    (e : instant x ≤ j.val) :
    Measurable[physicalHistory r Q j] (fun h => project h x) :=
  (q.phase_known ⟨instant x,x.property⟩).mono
    ((physicalHistory r Q).mono e) le_rfl

theorem Complete.project_known (q : Complete D y i a J F U r Q) (j : I) :
    Measurable[physicalHistory r Q j,available j] project := by
  rw [measurable_iff_le_map]
  refine iSup_le fun x => iSup_le fun e => ?_
  rw [observed_eq]
  intro E v
  obtain ⟨T,m,rfl⟩ := v
  have b : Measurable[physicalHistory r Q j] (prefixAt x ∘ project) := by
    let : MeasurableSpace Run := physicalHistory r Q j
    apply Measurable.of_eval
    intro y
    exact q.sample_known (x:=y.val) ((instant_le.mpr y.property).trans e)
  exact b m
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
