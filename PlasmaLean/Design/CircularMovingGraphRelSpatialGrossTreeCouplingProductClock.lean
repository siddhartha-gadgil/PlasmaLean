/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingReconstructAngular

/-! # The full laboratory clock for independent product extensions -/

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

abbrev labTime : Measure ℝ := volume.restrict (Ioc (0:ℝ) 10)

def labClock (μ : Measure Ω) : TimeLaw μ (Ω × ℝ) :=
  ⟨μ.prod labTime,Prod.fst,Prod.snd,measurable_fst,measurable_snd,
    fun {_} h => Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)⟩

theorem lab_restrict [IsFiniteMeasure μ] (v w : I) :
    (labClock μ).law.restrict ((labClock μ).span v w) =
      μ.prod (volume.restrict (Ioc v.val w.val)) := by
  have l : Ioc v.val w.val ⊆ Ioc (0:ℝ) 10 := Ioc_subset_Ioc v.property.1 w.property.2
  have h : (labClock μ).span v w = univ ×ˢ Ioc v.val w.val := by ext; simp [TimeLaw.span,labClock]
  rw [h]
  change (μ.prod labTime).restrict _ = _
  have m := Measure.prod_restrict (μ:=μ) (ν:=labTime) univ (Ioc v.val w.val)
  rw [← m,Measure.restrict_univ,labTime,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr l]

theorem lab_integral [IsFiniteMeasure μ] (d : Integrable r (μ.prod labTime))
    (v w : I) :
    (∫ z in (labClock μ).span v w, r z ∂(labClock μ).law) =
      ∫ z, ∫ t in Ioc v.val w.val, r (z,t) ∂volume ∂μ := by
  have a : IntegrableOn r ((labClock μ).span v w) (labClock μ).law := d.integrableOn
  rw [IntegrableOn,lab_restrict] at a
  rw [lab_restrict]
  exact integral_prod _ a

theorem lab_integrable [IsFiniteMeasure μ] (d : Integrable r (μ.prod labTime))
    (v w : I) : Integrable (fun z => ∫ t in Ioc v.val w.val, r (z,t)) μ := by
  have a : IntegrableOn r ((labClock μ).span v w) (labClock μ).law := d.integrableOn
  rw [IntegrableOn,lab_restrict] at a
  exact a.integral_prod_left

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
