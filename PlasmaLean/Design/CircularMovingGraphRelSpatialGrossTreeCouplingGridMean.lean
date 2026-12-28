/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridLifetime

/-! # Integrable conditional rewards indexed by the observed prefix -/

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

/-- Conditional integral evaluated at the latest observed phase state. -/
def prediction (J : ℕ → Kernel State State) (f : State → ℝ) (n : ℕ) (w : ℕ → State) :=
  ∫ z, f z ∂J n (w n)

/-- Conditional integrals for an occupation law can be evaluated on the
full past without reference to unobserved future states. -/
theorem joined_event (H : Measure (ℕ → State)) [IsFiniteMeasure H]
    (J : ℕ → Kernel State State) [IsFiniteKernel (J n)]
    {f : State → ℝ} (m : Measurable f) (h : Integrable f ((joined H J n).map Prod.snd))
    {U : Set (Past n)} (b : MeasurableSet U) :
    (∫ z in Prod.fst ⁻¹' U, f z.2 ∂joined H J n) =
      ∫ w in past n ⁻¹' U, prediction J f n w ∂H := by
  have j : Integrable (fun z => f z.2) (joined H J n) := h.comp_measurable measurable_snd
  have e : (Prod.fst : Past n × State → Past n) ⁻¹' U = U ×ˢ univ := by ext; simp
  have v : StronglyMeasurable (fun x => ∫ z, f z ∂nextLaw J n x) :=
    m.stronglyMeasurable.integral_kernel
  rw [e,joined,Measure.setIntegral_compProd b MeasurableSet.univ j.integrableOn]
  simp only [setIntegral_univ]
  rw [setIntegral_map b v.aestronglyMeasurable (past_meas n).aemeasurable]
  rfl

/-- Integrability of the marked marginal gives integrability of the
conditional integral as a function of the full trajectory. -/
theorem prediction_int (H : Measure (ℕ → State)) [IsFiniteMeasure H]
    (J : ℕ → Kernel State State) [IsFiniteKernel (J n)]
    {f : State → ℝ} (h : Integrable f ((joined H J n).map Prod.snd)) :
    Integrable (prediction J f n) H := by
  rw [joined_second,Measure.comp_eq_comp_const_apply] at h
  have k : Integrable (fun x => ∫ z, f z ∂J n x) (H.map (fun w => w n)) :=
    h.integral_comp
  exact k.comp_measurable (measurable_pi_apply _)

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- Every tensor reward is integrable at every sampled time. -/
theorem reward_int (h : u ∈ tests y i) (n : ℕ) :
    Integrable (fun w => u.1 (w n)) H := by
  have d := (p.step n).regular
  have := snapshot_finite d y i (τ n)
  have k := compact_int (compact d y i 0 10)
    (snapshot_inside d y i (p.step n).start) ((p.step n).tests_reg _ h).1
  rw [← p.marginal n] at k
  exact k.comp_measurable (measurable_pi_apply _)

/-- The measured generator prediction has finite expectation at each step. -/
theorem drift_int (h : u ∈ tests y i) (n : ℕ) :
    Integrable (prediction L u.2.1 n) H := by
  have := p.finite
  have := (p.step n).occupation
  apply prediction_int
  rw [p.occupied_map]
  exact ((p.step n).tests_reg _ h).2.2

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
