/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductCutoff

/-! # Lifting adaptive coefficients and their complements -/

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

namespace Stochastic

variable {Ω Z : Type} {mΩ : MeasurableSpace Ω} {mZ : MeasurableSpace Z}
    {ℱ : Filtration I mΩ} {μ : Measure Ω} {v w s t : I}
    {X Y U V : I → Ω → ℝ} {f h : Ω → ℝ} {g k : Z → ℝ}
variable {ρ : TimeLaw μ Z} {E : Set Ω}
variable {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {𝒢 : Filtration I mΩ'} {B : I → Ω' → ℝ} {r : Ω × ℝ → ℝ}

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem lab_lift_left {q : Ω × ℝ → Prop} (d : ∀ᵐ z ∂(labClock μ).law, q z) :
    ∀ᵐ z ∂(labClock (μ.prod ν)).law, q (z.1.1,z.2) := by
  have a : ∀ᵐ z ∂ν.prod (μ.prod labTime), q z.2 := Measure.quasiMeasurePreserving_snd.ae d
  have b := (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).prod (MeasurePreserving.id labTime)
  exact ((measurePreserving_prodAssoc ν μ labTime).comp b).quasiMeasurePreserving.ae a

theorem Approximation.left {F : ℕ → I → Ω → ℝ}
    (a : Approximation (labClock μ) ℱ F r) (𝒢 : Filtration I mΩ') :
    Approximation (labClock (μ.prod ν)) (jointPast ℱ 𝒢)
      (fun n => liftLeft Ω' (F n)) (fun z => r (z.1.1,z.2)) := by
  constructor
  · intro n v
    obtain ⟨C,k⟩ := (a.past n v).bound
    exact ⟨((a.past n v).adapted.measurable.comp (joint_left ℱ 𝒢 v)).stronglyMeasurable,
      C,Measure.quasiMeasurePreserving_fst.ae k⟩
  · obtain ⟨C,h⟩ := a.bounded
    exact ⟨C,lab_lift_left h⟩
  exact lab_lift_left a.limit

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem Approximation.offset {F : ℕ → I → Ω → ℝ}
    (a : Approximation ρ ℱ F g) (b : ℝ) :
    Approximation ρ ℱ (fun n v z => b - F n v z) (fun z => b - g z) := by
  constructor
  · intro n v
    obtain ⟨C,k⟩ := (a.past n v).bound
    exact ⟨stronglyMeasurable_const.sub (a.past n v).adapted,‖b‖+C,
      k.mono fun _ l => (norm_sub_le ..).trans (add_le_add le_rfl l)⟩
  · obtain ⟨C,h⟩ := a.bounded
    exact ⟨‖b‖+C,h.mono fun _ k n => (norm_sub_le ..).trans (add_le_add le_rfl (k n))⟩
  exact a.limit.mono fun _ h => tendsto_const_nhds.sub h

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
