/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartCensored

/-! # Adaptation of counts and accumulated intensity -/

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

theorem pathRisk_meas (m : Measurable a) (s v : ℝ) :
    Measurable (pathRisk a s v) :=
  Measurable.tsum (partRisk_meas m s v)

theorem clock_risk (m : Measurable a) (r : Arc) (s v : ℝ) :
    Measurable[clockHistory r v] (pathRisk a s v) := by
  intro A b
  refine ⟨pathRisk_meas m s v b,savedRisk a s v ⁻¹' A,
    ⟨savedRisk_meas m s v b,?_⟩,?_⟩
  · intro w z t u j k
    change savedRisk a s v (w,z,t) ∈ A ↔ savedRisk a s v (w,z,u) ∈ A
    rw [savedRisk_censored a s w z j k]
  intro h c n l j
  change pathRisk a s v h ∈ A ↔ savedRisk a s v (atVisit r n h) ∈ A
  rw [c.accumulated a s r l j]

def pulseHistory (r : Arc) : Filtration I (inferInstance : MeasurableSpace Run) where
  seq i := clockHistory r i.val
  mono' _ _ h := (clockHistory r).mono h
  le' _ := (clockHistory r).le _

def countBefore (i : I) : Run → ℝ := {h | finish h < i.val}.indicator 1
def accumulated (a : State → ℝ) (i : I) (h : Run) := (pathRisk a 0 i.val h).toReal
def compensated (a : State → ℝ) (i : I) := countBefore i - accumulated a i

theorem adapted_count (r : Arc) : StronglyAdapted (pulseHistory r) countBefore :=
  fun i => (stronglyMeasurable_const.indicator (clock_ended i.val r))

theorem adapted_risk (m : Measurable a) (r : Arc) :
    StronglyAdapted (pulseHistory r) (accumulated a) :=
  fun i => (clock_risk m r 0 i.val).ennreal_toReal.stronglyMeasurable

theorem adapted_compensated (m : Measurable a) (r : Arc) :
    StronglyAdapted (pulseHistory r) (compensated a) :=
  fun i => (adapted_count r i).sub (adapted_risk m r i)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
