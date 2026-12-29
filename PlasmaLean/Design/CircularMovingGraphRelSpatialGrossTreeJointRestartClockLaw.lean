/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartIntensity

/-! # Exact predictable conversion intensity evaluated at the actual joined phase -/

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

/-- This is the compensator identity on a single trajectory. The
rate is zero off the lifetime and otherwise evaluated at the current
physical time, position and momentum. There is no term for the
auxiliary restarts. -/
theorem Complete.rate_law (q : Complete D y i a J F U r Q)
    (e : MeasurableSet[clockHistory r s] T) (h : v ≤ 10) :
    Q (T ∩ finish ⁻¹' Ico s v) =
      ∫⁻ x in T, ∫⁻ t in Ico s v, intensity a x t ∂labTime ∂Q := by
  rw [q.compensator e h]
  exact lintegral_congr_ae ((ae_restrict_of_ae q.coherent).mono
    fun _ c => c.pathRisk_eq q.excursions.rate s v)

theorem Complete.conversions (q : Complete D y i a J F U r Q) :
    (Q.restrict {h | finish h < 10}).map Prod.fst = weight (occupied D y i 0 10) a := by
  let E := {x : State | x.1 < 10}
  have m : MeasurableSet E := measurableSet_lt measurable_fst measurable_const
  have l : ∀ᵐ x ∂acts F a, x ∈ state ⁻¹' E := by
    filter_upwards [acts_time q.excursions.toCohort q.excursions.rate q.excursions.bounds]
      with x h
    exact h.2.2.2.trans_lt h.2.2.1
  have j : ∀ᵐ x ∂sample D y i 10, x ∉ E :=
    (clock_stamp 10).mono fun _ e h => (show _ < (10:ℝ) from h).ne e
  have z : sample D y i 10 E = 0 := by simpa using ae_iff.mp j
  change (Q.restrict (Prod.fst ⁻¹' E)).map Prod.fst = _
  rw [← Measure.restrict_map measurable_fst m,← Measure.fst,q.ends,Measure.restrict_add,
    Measure.restrict_eq_zero.mpr z,add_zero,
    ← q.excursions.events,Measure.restrict_map state_meas m,
    Measure.restrict_eq_self_of_ae_mem l]

theorem Complete.surviving (q : Complete D y i a J F U r Q) :
    (Q.restrict {h | finish h = 10}).map Prod.fst = sample D y i 10 := by
  have z : {h | finish h = 10} =ᵐ[Q] {h | finish h < 10}ᶜ := by
    filter_upwards [q.coherent] with h c
    change finish h = 10 ↔ ¬ finish h < 10
    exact ⟨fun e => e.not_lt,fun e => le_antisymm c.interval.2.2 (le_of_not_gt e)⟩
  have := q.joined.finite
  have l := q.ends
  rw [← q.conversions,Measure.fst] at l
  rw [Measure.restrict_congr_set z]
  apply (Measure.add_right_inj ((Q.restrict {h | finish h < 10}).map Prod.fst) _ _).mp
  rw [← Measure.map_add _ _ measurable_fst,
    Measure.restrict_add_restrict_compl (measurableSet_lt finish_meas measurable_const)]
  exact l
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
