/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingProductMoments

/-! # Deterministic filtration and projections on a product probability space -/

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

def jointPast (ℱ : Filtration I mΩ) (𝒢 : Filtration I mΩ') :
    Filtration I (mΩ.prod mΩ') :=
  ⟨fun v => (ℱ v).prod (𝒢 v),
    fun _ _ h => MeasurableSpace.prod_mono (ℱ.mono h) (𝒢.mono h),
    fun v => MeasurableSpace.prod_mono (ℱ.le v) (𝒢.le v)⟩

theorem joint_left (ℱ : Filtration I mΩ) (𝒢 : Filtration I mΩ') (v : I) :
    @Measurable (Ω × Ω') Ω (jointPast ℱ 𝒢 v) (ℱ v) Prod.fst :=
  @measurable_fst Ω Ω' (ℱ v) (𝒢 v)

theorem joint_right (ℱ : Filtration I mΩ) (𝒢 : Filtration I mΩ') (v : I) :
    @Measurable (Ω × Ω') Ω' (jointPast ℱ 𝒢 v) (𝒢 v) Prod.snd :=
  @measurable_snd Ω Ω' (ℱ v) (𝒢 v)

theorem joint_section_left (ℱ : Filtration I mΩ) (𝒢 : Filtration I mΩ') (v : I) (y : Ω') :
    @Measurable Ω (Ω × Ω') (ℱ v) (jointPast ℱ 𝒢 v) (fun x => (x,y)) :=
  @measurable_prodMk_right Ω Ω' (ℱ v) (𝒢 v) y

theorem joint_section_right (ℱ : Filtration I mΩ) (𝒢 : Filtration I mΩ') (v : I) (x : Ω) :
    @Measurable Ω' (Ω × Ω') (𝒢 v) (jointPast ℱ 𝒢 v) (Prod.mk x) :=
  @measurable_prodMk_left Ω Ω' (ℱ v) (𝒢 v) x

def liftLeft (Ω' : Type) (X : I → Ω → ℝ) (v : I) (z : Ω × Ω') := X v z.1

def liftRight (Ω : Type) (B : I → Ω' → ℝ) (v : I) (z : Ω × Ω') := B v z.2

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
