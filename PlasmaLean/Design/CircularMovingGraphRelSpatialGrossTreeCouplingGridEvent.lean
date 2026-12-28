/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridMean

/-! # The exact integrated generator identity against every event of the past -/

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

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- The sampled endpoint has the stated conditional reward given the entire
recorded past. -/
theorem endpoint_event (h : u ∈ tests y i) {U : Set (Past n)} (m : MeasurableSet U) :
    (∫ w in past n ⁻¹' U, u.1 (w (n+1)) ∂H) =
      ∫ w in past n ⁻¹' U, prediction K u.1 n w ∂H := by
  have := p.finite
  have := (p.step n).endpoint
  have a := ((p.step n).tests_reg _ h).1.measurable
  have b : Integrable u.1 ((joined H K n).map Prod.snd) := by
    rw [p.joint,Measure.map_map measurable_snd (past_next_meas n)]
    exact (integrable_map_measure a.aestronglyMeasurable
      (measurable_snd.comp (past_next_meas n)).aemeasurable).mpr (p.reward_int h _)
  rw [← joined_event H K a b m,p.joint,
    setIntegral_map (measurable_fst m) (f:=fun z => u.1 z.2)
      (a.comp measurable_snd).aestronglyMeasurable (past_next_meas n).aemeasurable]
  rfl

/-- Given any event in the full observation history, the change in expected
reward equals the corresponding conditional generator prediction. -/
theorem change_event (h : u ∈ tests y i) {U : Set (Past n)} (m : MeasurableSet U) :
    (∫ w in past n ⁻¹' U, u.1 (w (n+1)) ∂H) =
      (∫ w in past n ⁻¹' U, u.1 (w n) ∂H) +
        ∫ w in past n ⁻¹' U, prediction L u.2.1 n w ∂H := by
  rw [p.endpoint_event h m,← integral_add (p.reward_int h n).restrict (p.drift_int h n).restrict]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (p.coordinate_ae ((p.step n).dynkin _ h))] with w e
  exact (sub_eq_iff_eq_add'.mp e.2.2)

/-- The conditional drift is exactly the integral of the measured SI
generator over the joint past and occupation law, with the same event. -/
theorem dynkin_event (h : u ∈ tests y i) {U : Set (Past n)} (m : MeasurableSet U) :
    (∫ w in past n ⁻¹' U, u.1 (w (n+1)) ∂H) -
      (∫ w in past n ⁻¹' U, u.1 (w n) ∂H) =
      ∫ z in Prod.fst ⁻¹' U, u.2.1 z.2 ∂joined H L n := by
  have := p.finite
  have := (p.step n).occupation
  have j : Integrable u.2.1 ((joined H L n).map Prod.snd) := by
    rw [p.occupied_map]
    exact ((p.step n).tests_reg _ h).2.2
  rw [p.change_event h m,joined_event H L ((p.step n).tests_reg _ h).2.1 j m,
    add_sub_cancel_left]

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
