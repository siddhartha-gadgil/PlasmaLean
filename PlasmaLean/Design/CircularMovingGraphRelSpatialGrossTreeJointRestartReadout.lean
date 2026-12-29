/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartTransfer

/-! # The canonical trajectory law without auxiliary coordinates -/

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

theorem Complete.motion_readout (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) :
    Martingale (motionReadout u₁) available (Q.map project) := by
  refine q.transfer (q.generator_martingale d l) ?_ ?_
  · intro j
    obtain ⟨p,m,_⟩ := regular_test d l
    exact ((p.measurable.comp (travel_adapted j).measurable).sub
      (observedDebit_meas m j)).stronglyMeasurable
  intro j
  exact q.dynamics.mono fun _ e => (e.motionReadout_eq u₁ j).symm

theorem Complete.conversion_readout (q : Complete D y i a J F U r Q) :
    Martingale (conversionReadout a) available (Q.map project) := by
  refine q.transfer q.conversion_martingale ?_ ?_
  · intro j
    have m := measurableSet_lt (travel_adapted j).measurable.fst
      (measurable_const (a:=j.val))
    exact (stronglyMeasurable_const.indicator m).sub
      (observedDebit_meas q.excursions.rate j).stronglyMeasurable
  intro j
  filter_upwards [q.dynamics,q.accrual] with h v b
  simp only [Function.comp_apply,compensated,conversionReadout,Pi.sub_apply,
    v.countReadout_eq,v.observedDebit_eq,b]

theorem Complete.project_start (q : Complete D y i a J F U r Q) :
    (Q.map project).map (fun z => z first) = J := by
  rw [Measure.map_map (measurable_pi_apply _) project_meas]
  exact (Measure.map_congr (q.dynamics.mono fun _ d => d.project_first)).trans q.joined.starts

theorem Complete.project_end (q : Complete D y i a J F U r Q) :
    (Q.map project).map (fun z => z last) =
      weight (occupied D y i 0 10) a + sample D y i 10 := by
  rw [Measure.map_map (measurable_pi_apply _) project_meas]
  exact (Measure.map_congr (q.dynamics.mono fun _ d => d.project_last)).trans q.ends
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
