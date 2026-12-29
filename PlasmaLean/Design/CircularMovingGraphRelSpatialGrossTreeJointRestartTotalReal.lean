/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartVisitJet

/-! # Integrating a signed sum over all visits to a finite trajectory -/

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

def visitValue (r : Arc) (g : Visit → ℝ) (n : ℕ) : Run → ℝ :=
  (Join.available State Arc n).indicator (g ∘ atVisit r n)

def visitSum (r : Arc) (g : Visit → ℝ) (h : Run) := ∑' n, visitValue r g n h

theorem visitValue_meas {g : Visit → ℝ} (m : Measurable g) (r : Arc) (n : ℕ) :
    Measurable (visitValue r g n) :=
  (m.comp (visit_meas r n)).indicator (Join.available_meas n)

theorem visitSum_eq (r : Arc) (g : Visit → ℝ) (h : Run) :
    visitSum r g h = ∑ n ∈ Finset.range (Join.length h), g (atVisit r n h) := by
  rw [visitSum,tsum_eq_sum (s:=Finset.range (Join.length h))]
  · refine Finset.sum_congr rfl fun n i => ?_
    exact indicator_of_mem (show h ∈ Join.available State Arc n from Finset.mem_range.mp i) _
  intro n i
  exact indicator_of_notMem (show h ∉ Join.available State Arc n from
    fun j => i (Finset.mem_range.mpr j)) _

theorem visit_norm_sum {g : Visit → ℝ} (m : Measurable g) (r : Arc) (Q : Measure Run) :
    (∑' n, ∫⁻ h, ‖visitValue r g n h‖ₑ ∂Q) = ∫⁻ x, ‖g x‖ₑ ∂readings r Q := by
  rw [readings,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [reading,lintegral_map m.eNorm (visit_meas r n),
    ← lintegral_indicator (Join.available_meas n)]
  apply lintegral_congr
  intro h
  by_cases e : h ∈ Join.available State Arc n <;> simp [visitValue,e]

theorem visitSum_integrable {g : Visit → ℝ} (m : Measurable g)
    (l : Integrable g (readings r Q)) : Integrable (visitSum r g) Q := by
  refine ⟨(Measurable.tsum (visitValue_meas m r)).aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  have k := l.hasFiniteIntegral
  unfold HasFiniteIntegral at k
  rw [← visit_norm_sum m,← lintegral_tsum (fun n =>
    (visitValue_meas m r n).eNorm.aemeasurable)] at k
  refine lt_of_le_of_lt (lintegral_mono fun h => ?_) k
  rw [visitSum_eq]
  refine (eNorm_sum_le _ _).trans ?_
  have j : (∑ n ∈ Finset.range (Join.length h), ‖g (atVisit r n h)‖ₑ) =
      ∑ n ∈ Finset.range (Join.length h), ‖visitValue r g n h‖ₑ := by
    refine Finset.sum_congr rfl fun n i => ?_
    rw [visitValue,indicator_of_mem (show h ∈ Join.available State Arc n from Finset.mem_range.mp i)]
    rfl
  rw [j]
  exact sum_le_tsum _

theorem visitSum_integral {g : Visit → ℝ} (m : Measurable g)
    (l : Integrable g (readings r Q)) :
    (∫ h, visitSum r g h ∂Q) = ∫ x, g x ∂readings r Q := by
  have k := (visit_norm_sum m r Q).trans_lt l.hasFiniteIntegral
  unfold visitSum
  rw [integral_tsum (fun n => (visitValue_meas m r n).aestronglyMeasurable) k.ne,
    readings,integral_sum_measure (μ:=fun n => reading r n Q) l]
  apply tsum_congr
  intro n
  rw [visitValue,integral_indicator (Join.available_meas n),reading,
    integral_map (visit_meas r n).aemeasurable m.aestronglyMeasurable]
  rfl
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
