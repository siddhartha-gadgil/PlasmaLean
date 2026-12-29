/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartCount

/-! # Finite cumulative intensity and the two predictable increments -/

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

variable {j k : I}

theorem Coherent.pathRisk_add (c : Coherent h₀) (m : Measurable a) (l : j ≤ k) :
    pathRisk a 0 k.val h₀ = pathRisk a 0 j.val h₀ + pathRisk a j.val k.val h₀ := by
  have b : Disjoint (Ico 0 j.val) (Ico j.val k.val) :=
    disjoint_left.mpr fun _ i d => i.2.not_ge d.1
  rw [c.pathRisk_eq m,c.pathRisk_eq m,c.pathRisk_eq m,
    ← Ico_union_Ico_eq_Ico j.property.1 (show j.val ≤ k.val from l),lintegral_union measurableSet_Ico b]

theorem Complete.risk_finite (q : Complete D y i a J F U r Q) (j : I) :
    (∫⁻ h, pathRisk a 0 j.val h ∂Q) ≠ ⊤ := by
  have := q.joined.finite
  have e := q.compensator (s:=0) (T:=univ) MeasurableSet.univ j.property.2
  rw [Measure.restrict_univ] at e
  rw [← e]
  exact measure_ne_top _ _

theorem count_integrable [IsFiniteMeasure Q] (j : I) : Integrable (countBefore j) Q :=
  (integrable_const (1:ℝ)).indicator (measurableSet_lt finish_meas measurable_const)

theorem Complete.risk_integrable (q : Complete D y i a J F U r Q) (j : I) :
    Integrable (accumulated a j) Q :=
  integrable_toReal_of_lintegral_ne_top (pathRisk_meas q.excursions.rate _ _).aemeasurable
    (q.risk_finite j)

theorem count_add [IsFiniteMeasure Q] (l : j ≤ k) (T : Set Run) :
    (∫ h in T, countBefore k h ∂Q) =
      (∫ h in T, countBefore j h ∂Q) + Q.real (T ∩ finish ⁻¹' Ico j.val k.val) := by
  have p : {h | finish h < k.val} =
      {h | finish h < j.val} ∪ finish ⁻¹' Ico j.val k.val := by
    ext h
    change finish h < k.val ↔ finish h < j.val ∨ j.val ≤ finish h ∧ finish h < k.val
    have y : j.val ≤ k.val := l
    exact ⟨fun t => (lt_or_ge (finish h) j.val).imp_right (fun k => ⟨k,t⟩),
      fun t => t.elim (fun i => i.trans_le y) And.right⟩
  have b : Disjoint {h | finish h < j.val} (finish ⁻¹' Ico j.val k.val) :=
    disjoint_left.mpr fun _ i d => (show _ < j.val from i).not_ge d.1
  rw [countBefore,countBefore,integral_indicator_one (measurableSet_lt finish_meas measurable_const),
    integral_indicator_one (measurableSet_lt finish_meas measurable_const),p,
    measureReal_union b (finish_meas measurableSet_Ico),
    measureReal_restrict_apply (finish_meas measurableSet_Ico),inter_comm _ T]

theorem Complete.risk_add (q : Complete D y i a J F U r Q)
    (l : j ≤ k) (e : MeasurableSet[pulseHistory r j] T) :
    (∫ h in T, accumulated a k h ∂Q) =
      (∫ h in T, accumulated a j h ∂Q) + Q.real (T ∩ finish ⁻¹' Ico j.val k.val) := by
  have := q.joined.finite
  have b (n : I) : (∫⁻ h in T, pathRisk a 0 n.val h ∂Q) ≠ ⊤ :=
    ne_top_of_le_ne_top (q.risk_finite n) (setLIntegral_le_lintegral _ _)
  have z (n : I) : (∫ h in T, accumulated a n h ∂Q) =
      (∫⁻ h in T, pathRisk a 0 n.val h ∂Q).toReal :=
    integral_toReal (pathRisk_meas q.excursions.rate _ _).aemeasurable
      (ae_lt_top (pathRisk_meas q.excursions.rate _ _) (b n))
  have u : pathRisk a 0 k.val =ᵐ[Q.restrict T]
      (fun h => pathRisk a 0 j.val h + pathRisk a j.val k.val h) :=
    (ae_restrict_of_ae q.coherent).mono fun _ c => c.pathRisk_add q.excursions.rate l
  rw [z k,z j,lintegral_congr_ae u,lintegral_add_left (pathRisk_meas q.excursions.rate _ _),
    ← q.compensator (s:=j.val) e k.property.2,ENNReal.toReal_add (b j) (measure_ne_top _ _)]
  rfl
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
