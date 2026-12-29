/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartSnapshot

/-! # The joined trajectory realizes the entire prescribed occupation measure -/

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

def inPulse := {p : Run × ℝ | p.2 ∈ Icc (birth p.1) (finish p.1)}

theorem inPulse_meas : MeasurableSet inPulse :=
  (measurableSet_le (birth_meas.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (finish_meas.comp measurable_fst))

def exposureTime (Q : Measure Run) := (Q.prod labTime).restrict inPulse

theorem Complete.occupation (q : Complete D y i a J F U r Q) (d : Regular D) :
    MeasurePreserving (Function.uncurry phase) (exposureTime Q) (occupied D y i 0 10) := by
  have := q.joined.finite
  refine ⟨phase_meas,?_⟩
  ext V m
  have j : Measurable (V.indicator (1 : State → ℝ≥0∞)) := measurable_const.indicator m
  rw [Measure.map_apply phase_meas m,exposureTime,Measure.restrict_apply (phase_meas m),
    Measure.prod_apply_symm ((phase_meas m).inter inPulse_meas),
    ← lintegral_indicator_one m,full_occupation d y i j]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t e
  rw [lintegral_indicator_one m,← q.active (show t ∈ I from ⟨e.1.le,e.2⟩),
    Measure.map_apply (atTime_meas t) m,Measure.restrict_apply (atTime_meas t m)]
  rfl
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
