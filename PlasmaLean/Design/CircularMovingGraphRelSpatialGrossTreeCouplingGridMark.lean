/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridRecord

/-! # Conditional occupation represented on a common history space -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}

/-- Lift the occupation to the common history space using the state
at the start of the step. Only the history up to this index is used
for the conditional generator identity. -/
def mark (H : Measure (ℕ → State)) (L : ℕ → Kernel State State) (n : ℕ) :=
  H ⊗ₘ (L n).comap (fun w => w n) (measurable_pi_apply n)

/-- Occupation on the coarse interval between two indices. -/
def between (H : Measure (ℕ → State)) (L : ℕ → Kernel State State) (n m : ℕ) :=
  ∑ j ∈ Finset.Ico n m, mark H L j

/-- Adding the final step adds precisely its occupation. -/
theorem between_succ (H : Measure (ℕ → State)) (L : ℕ → Kernel State State) (h : n ≤ m) :
    between H L n (m+1) = between H L n m + mark H L m :=
  Finset.sum_Ico_succ_top h _

/-- The common-space occupation evaluates conditional predictions on
measurable events. -/
theorem mark_event (H : Measure (ℕ → State)) [IsFiniteMeasure H]
    (L : ℕ → Kernel State State) [IsFiniteKernel (L n)]
    {f : State → ℝ} (j : Integrable f ((mark H L n).map Prod.snd))
    {U : Set (ℕ → State)} (v : MeasurableSet U) :
    (∫ z in Prod.fst ⁻¹' U, f z.2 ∂mark H L n) =
      ∫ w in U, prediction L f n w ∂H := by
  have a : Integrable (fun z => f z.2) (mark H L n) := j.comp_measurable measurable_snd
  have e : (Prod.fst : (ℕ → State) × State → (ℕ → State)) ⁻¹' U = U ×ˢ univ := by ext; simp
  rw [e,mark,Measure.setIntegral_compProd v MeasurableSet.univ a.integrableOn]
  simp only [setIntegral_univ]
  rfl

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- The second marginal is the measured occupation on this step. -/
theorem mark_second (n : ℕ) :
    (mark H L n).map Prod.snd = occupied D y i (τ n) (τ (n+1)) := by
  have := p.finite
  have := (p.step n).occupation
  rw [mark,← Measure.snd,Measure.snd_compProd,← (p.step n).visits,
    ← p.marginal n,Measure.bind_map (measurable_pi_apply _).aemeasurable (L n).aemeasurable]
  rfl

/-- The first marginal is bounded by elapsed time times the common law. -/
theorem mark_first (n : ℕ) :
    (mark H L n).map Prod.fst ≤ ENNReal.ofReal (τ (n+1) - τ n) • H := by
  have := p.finite
  have := (p.step n).occupation
  rw [Measure.le_iff]
  intro U m
  let c := ENNReal.ofReal (τ (n+1) - τ n)
  rw [Measure.map_apply measurable_fst m,mark,Measure.compProd_apply (measurable_fst m),
    smul_apply,smul_eq_mul]
  refine le_trans (b:=∫⁻ w, U.indicator (fun _ => c) w ∂H) (lintegral_mono ?_) ?_
  · intro w
    change L n (w n) (Prod.mk w ⁻¹' (Prod.fst ⁻¹' U : Set ((ℕ → State) × State))) ≤ _
    by_cases j : w ∈ U
    · rw [indicator_of_mem j]
      exact (measure_mono (subset_univ _)).trans ((p.step n).bound _)
    have e : Prod.mk w ⁻¹' (Prod.fst ⁻¹' U : Set ((ℕ → State) × State)) = ∅ := by
      ext z
      simp [j]
    rw [e,measure_empty,indicator_of_notMem j]
  rw [lintegral_indicator m,setLIntegral_const]

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
