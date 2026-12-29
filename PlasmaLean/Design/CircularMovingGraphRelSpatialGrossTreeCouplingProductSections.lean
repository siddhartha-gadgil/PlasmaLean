/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductFiltration

/-! # Product multipliers may be conditioned one coordinate at a time -/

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

variable {b : Ω × Ω' → ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
theorem Multiplier.section_right
    (m : Multiplier (jointPast ℱ 𝒢) (μ.prod ν) v b) :
    ∀ᵐ x ∂μ, Multiplier 𝒢 ν v (fun y => b (x,y)) := by
  obtain ⟨C,h⟩ := m.bound
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x e
  exact ⟨(m.adapted.measurable.comp (joint_section_right ℱ 𝒢 v x)).stronglyMeasurable,C,e⟩

theorem Multiplier.section_left
    (m : Multiplier (jointPast ℱ 𝒢) (μ.prod ν) v b) :
    ∀ᵐ y ∂ν, Multiplier ℱ μ v (fun x => b (x,y)) := by
  obtain ⟨C,h⟩ := m.bound
  have k : ∀ᵐ z ∂ν.prod μ, ‖b z.swap‖ ≤ C :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod k] with y e
  exact ⟨(m.adapted.measurable.comp (joint_section_left ℱ 𝒢 v y)).stronglyMeasurable,C,e⟩

theorem transfer_left (d : Integrable f μ) (e : Integrable h μ)
    (q : ∀ a, Multiplier ℱ μ v a → ∫ z, a z * f z ∂μ = ∫ z, a z * h z ∂μ)
    (m : Multiplier (jointPast ℱ 𝒢) (μ.prod ν) v b) :
    ∫ z, b z * f z.1 ∂μ.prod ν = ∫ z, b z * h z.1 ∂μ.prod ν := by
  apply (integral_prod_symm _ (m.integrable (d.comp_fst ν))).trans
  apply Eq.trans _ (integral_prod_symm _ (m.integrable (e.comp_fst ν))).symm
  exact integral_congr_ae (m.section_left.mono fun _ t => q _ t)

theorem transfer_right {f h : Ω' → ℝ} (d : Integrable f ν) (e : Integrable h ν)
    (q : ∀ a, Multiplier 𝒢 ν v a → ∫ z, a z * f z ∂ν = ∫ z, a z * h z ∂ν)
    (m : Multiplier (jointPast ℱ 𝒢) (μ.prod ν) v b) :
    ∫ z, b z * f z.2 ∂μ.prod ν = ∫ z, b z * h z.2 ∂μ.prod ν := by
  apply (integral_prod _ (m.integrable (d.comp_snd μ))).trans
  apply Eq.trans _ (integral_prod _ (m.integrable (e.comp_snd μ))).symm
  exact integral_congr_ae (m.section_right.mono fun _ t => q _ t)

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
