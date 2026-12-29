/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductTesting

/-! # Product lifts preserve continuous martingales and time integrability -/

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

theorem SquareMartingale.left (p : SquareMartingale ℱ μ X) (𝒢 : Filtration I mΩ') :
    SquareMartingale (jointPast ℱ 𝒢) (μ.prod ν) (liftLeft Ω' X) := by
  have a : StronglyAdapted (jointPast ℱ 𝒢) (liftLeft Ω' X) :=
    fun v => ((p.adapted.stronglyAdapted v).measurable.comp
      (joint_left ℱ 𝒢 v)).stronglyMeasurable
  have b (v : I) : MemLp (liftLeft Ω' X v) 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq ((a v).mono ((jointPast ℱ 𝒢).le v)).aestronglyMeasurable).mpr
      ((p.square v).integrable_sq.comp_fst ν)
  refine square_criterion a b (Measure.quasiMeasurePreserving_fst.ae p.continuous)
    (Measure.quasiMeasurePreserving_fst.ae p.initial) ?_
  exact fun v w e _ m => transfer_left (p.adapted.integrable w) (p.adapted.integrable v)
    (fun _ h => p.weighted e h) m

theorem SquareMartingale.right (p : SquareMartingale 𝒢 ν B) (ℱ : Filtration I mΩ) :
    SquareMartingale (jointPast ℱ 𝒢) (μ.prod ν) (liftRight Ω B) := by
  have a : StronglyAdapted (jointPast ℱ 𝒢) (liftRight Ω B) :=
    fun v => ((p.adapted.stronglyAdapted v).measurable.comp
      (joint_right ℱ 𝒢 v)).stronglyMeasurable
  have b (v : I) : MemLp (liftRight Ω B v) 2 (μ.prod ν) :=
    (memLp_two_iff_integrable_sq ((a v).mono ((jointPast ℱ 𝒢).le v)).aestronglyMeasurable).mpr
      ((p.square v).integrable_sq.comp_snd μ)
  refine square_criterion a b (Measure.quasiMeasurePreserving_snd.ae p.continuous)
    (Measure.quasiMeasurePreserving_snd.ae p.initial) ?_
  exact fun v w e _ m => transfer_right (p.adapted.integrable w) (p.adapted.integrable v)
    (fun _ h => p.weighted e h) m

theorem time_right {g : Ω' × ℝ → ℝ} (a : Integrable g (ν.prod labTime)) :
    Integrable (fun z : (Ω × Ω') × ℝ => g (z.1.2,z.2)) ((μ.prod ν).prod labTime) := by
  have e := a.comp_snd μ
  exact ((measurePreserving_prodAssoc μ ν labTime).integrable_comp e.aestronglyMeasurable).mpr e

theorem time_left (a : Integrable r (μ.prod labTime)) :
    Integrable (fun z : (Ω × Ω') × ℝ => r (z.1.1,z.2)) ((μ.prod ν).prod labTime) := by
  have e := time_right (μ:=ν) a
  have b := (Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).prod (MeasurePreserving.id labTime)
  exact (b.integrable_comp e.aestronglyMeasurable).mpr e

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
