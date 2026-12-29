/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartDebit

/-! # The corrected physical process on the completed trajectory -/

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

def kineticProcess (u : Transition.Jet State) (j : I) (h : Run) :=
  correctedPhase u h j.val

theorem Complete.adapted_process (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) :
    StronglyAdapted (physicalHistory r Q) (kineticProcess u₁) := by
  intro j
  obtain ⟨m,b,_⟩ := regular_test d l
  exact ((m.measurable.comp (q.phase_known j)).sub (q.debit_known j b)).stronglyMeasurable

theorem Complete.process_integrable (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) (j : I) :
    Integrable (kineticProcess u₁ j) Q := by
  have := q.joined.finite
  let o : I := ⟨0,le_rfl,by norm_num⟩
  obtain ⟨C,k⟩ := (compact d y i 0 10).exists_bound_of_continuousOn
    (regular_test d l).1.continuousOn
  have m : Integrable (kineticProcess u₁ o) Q := by
    have b := (q.adapted_process d l o).mono ((physicalHistory r Q).le o)
    refine (integrable_const C).mono' b.aestronglyMeasurable ?_
    filter_upwards [q.dynamics] with h v
    have w : min o.val (finish h) ≤ birth h := (min_le_left ..).trans v.interval.1.le
    rw [kineticProcess,correctedPhase,debit,Ioc_eq_empty_of_le w,setIntegral_empty,sub_zero]
    exact k _ (v.all_phases o.val).1
  have n := (q.centered_phase d l (show o ≤ j from j.property.1)
    (T:=univ) MeasurableSet.univ).1
  exact (n.add m).congr (ae_of_all _ fun h => sub_add_cancel _ _)

theorem Complete.generator_martingale (q : Complete D y i a J F U r Q)
    (d : Regular D) (l : u₁ ∈ tests y i) :
    Martingale (kineticProcess u₁) (physicalHistory r Q) Q := by
  have := q.joined.finite
  have m := q.adapted_process d l
  have b := q.process_integrable d l
  refine ⟨m,?_⟩
  intro j k e
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((physicalHistory r Q).le j) (b k)
    (fun _ _ _ => (b j).integrableOn) ?_ (m j).aestronglyMeasurable
  intro T v _
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← integral_sub (b k).integrableOn (b j).integrableOn]
  exact q.centered_observed d l e v
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
