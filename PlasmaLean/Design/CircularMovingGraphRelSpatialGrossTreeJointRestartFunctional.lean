/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartMartingale

/-! # Integrating an additive observable of all visited excursions -/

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

def perVisit (g : Arc → ℝ≥0∞) (n : ℕ) : Run → ℝ≥0∞ :=
  (Join.available State Arc n).indicator (fun h => g (Join.entry h n))

def total (g : Arc → ℝ≥0∞) (h : Run) := ∑' n, perVisit g n h

theorem perVisit_meas {g : Arc → ℝ≥0∞} (m : Measurable g) (n : ℕ) :
    Measurable (perVisit g n) :=
  (m.comp (Join.entry_meas n)).indicator (Join.available_meas n)

theorem total_meas {g : Arc → ℝ≥0∞} (m : Measurable g) : Measurable (total g) :=
  Measurable.tsum (perVisit_meas m)

theorem Complete.total_eq (q : Complete D y i a J F U r Q) {g : Arc → ℝ≥0∞}
    (m : Measurable g) :
    (∫⁻ h, total g h ∂Q) = ∫⁻ x, g x ∂arcs F := by
  unfold total
  rw [← q.joined.intensity,Join.visits,lintegral_sum_measure,
    lintegral_tsum (fun n => (perVisit_meas m n).aemeasurable)]
  apply tsum_congr
  intro n
  rw [Join.slot,lintegral_map m (Join.entry_meas n),perVisit,
    lintegral_indicator (Join.available_meas n)]

theorem total_finite_sum (g : Arc → ℝ≥0∞) (h : Run) :
    total g h = ∑ n ∈ Finset.range (Join.length h), g (Join.entry h n) := by
  rw [total,tsum_eq_sum (s:=Finset.range (Join.length h))]
  · refine Finset.sum_congr rfl fun n i => ?_
    exact indicator_of_mem (show h ∈ Join.available State Arc n from Finset.mem_range.mp i) _
  intro n i
  exact indicator_of_notMem (show h ∉ Join.available State Arc n from
    fun j => i (Finset.mem_range.mpr j)) _

theorem total_one {g : Arc → ℝ≥0∞} (h : Run) (j : n < Join.length h)
    (z : ∀ m < Join.length h, m ≠ n → g (Join.entry h m) = 0) :
    total g h = g (Join.entry h n) := by
  rw [total_finite_sum,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr j)
    (fun m k => z m (Finset.mem_range.mp k))]

theorem total_zero {g : Arc → ℝ≥0∞} (h : Run)
    (z : ∀ m < Join.length h, g (Join.entry h m) = 0) : total g h = 0 := by
  rw [total_finite_sum]
  exact Finset.sum_eq_zero fun m k => z m (Finset.mem_range.mp k)
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
