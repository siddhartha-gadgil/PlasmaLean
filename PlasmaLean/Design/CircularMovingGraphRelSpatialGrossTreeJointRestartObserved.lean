/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartProjection

/-! # Phase-only observations of the lifetime and integrated generator -/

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

def cutoff (j : I) (z : Book) : Book :=
  fun x => if instant x ≤ j.val then z x else z first

theorem first_known (j : I) : Measurable[available j] (fun z : Book => z first) :=
  (current_known _).mono (observed_le (by rw [instant_first]; exact j.property.1)) le_rfl

theorem cutoff_meas (j : I) : Measurable[available j] (cutoff j) := by
  let : MeasurableSpace Book := available j
  apply Measurable.of_eval
  intro x
  by_cases b : instant x ≤ j.val
  · simpa only [cutoff,ite_eq_left b] using (current_known x).mono (observed_le b) le_rfl
  simpa only [cutoff,ite_eq_right b] using first_known j

theorem cutoff_eq (b : t ∈ Icc 0 j.val) (z : Book) : travel (cutoff j z) t = travel z t := by
  have m (n : ℕ) : readout n (cutoff j z,t) = readout n (z,t) := by
    simp only [readout,cutoff,ite_eq_left ((preceding_le n b.1).trans b.2)]
  unfold travel recovered
  simp_rw [m]

def observedDebit (g : State → ℝ) (j : I) (z : Book) :=
  ∫ t in Ioc (z first).1 (min j.val (travel z j.val).1), g (travel (cutoff j z) t)

theorem observedDebit_meas (m : Measurable g) (j : I) :
    Measurable[available j] (observedDebit g j) := by
  have p := recovered_meas
  have c := cutoff_meas j
  let : MeasurableSpace Book := available j
  exact debit_aux (p:=fun z => travel (cutoff j z)) (first_known j).fst
    (measurable_const.min (travel_adapted j).measurable.fst)
    (p.comp ((c.comp measurable_fst).prodMk measurable_snd)) m

theorem Dynamics.observed_end (d : Dynamics D y i h₀) (j : I) :
    min j.val (travel (project h₀) j.val).1 = min j.val (finish h₀) := by
  rw [d.project_travel j.property,(d.all_phases _).2]
  rcases le_total (birth h₀) j.val with l|l
  · rw [max_eq_right (le_min l d.interval.2.1.le),min_eq_right (min_le_left ..)]
  rw [min_eq_left (l.trans d.interval.2.1.le),max_eq_left l,min_eq_left l]

theorem Dynamics.observedDebit_eq (d : Dynamics D y i h₀) (g : State → ℝ) (j : I) :
    observedDebit g j (project h₀) = debit g h₀ j.val := by
  rw [observedDebit,d.project_first,d.observed_end,debit]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro t e
  have b : t ∈ Icc 0 j.val := ⟨d.interval.1.le.trans e.1.le,e.2.trans (min_le_left ..)⟩
  dsimp only
  rw [cutoff_eq b,d.project_travel ⟨b.1,b.2.trans j.property.2⟩]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
