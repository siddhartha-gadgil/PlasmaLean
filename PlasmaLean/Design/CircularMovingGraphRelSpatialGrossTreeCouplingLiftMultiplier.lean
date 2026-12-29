/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftTime

/-! # Multiplier estimates on the sample and time laws -/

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
namespace Multiplier


theorem meas (a : Multiplier ℱ μ v f) : Measurable f :=
  (a.adapted.mono (ℱ.le v)).measurable

theorem neg (a : Multiplier ℱ μ v f) : Multiplier ℱ μ v (-f) := by
  obtain ⟨C,b⟩ := a.bound
  exact ⟨a.adapted.neg,C,by simpa using b⟩

theorem one (ℱ : Filtration I mΩ) (μ : Measure Ω) (v : I) : Multiplier ℱ μ v 1 :=
  ⟨stronglyMeasurable_const,1,Eventually.of_forall fun _ => by simp⟩

theorem mul (a : Multiplier ℱ μ v f) (b : Multiplier ℱ μ v h) : Multiplier ℱ μ v (f*h) := by
  obtain ⟨C,m⟩ := a.bound
  obtain ⟨E,l⟩ := b.bound
  refine ⟨a.adapted.mul b.adapted,C*E,?_⟩
  filter_upwards [m,l] with z d e
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul d e (norm_nonneg _) ((norm_nonneg _).trans d)

theorem two [IsFiniteMeasure μ] (a : Multiplier ℱ μ v f) (k : MemLp h 2 μ) :
    MemLp (f * h) 2 μ := by
  obtain ⟨C,b⟩ := a.bound
  have d : MemLp f ∞ μ := MemLp.of_bound a.meas.aestronglyMeasurable C b
  exact d.fun_mul k

theorem integrable (a : Multiplier ℱ μ v f) (k : Integrable h μ) : Integrable (f * h) μ := by
  obtain ⟨_,b⟩ := a.bound
  exact k.bdd_mul a.meas.aestronglyMeasurable b


theorem later (a : Multiplier ℱ μ v f) (q : v ≤ w) : Multiplier ℱ μ w f :=
  ⟨a.adapted.mono (ℱ.mono q),a.bound⟩

theorem lifted (a : Multiplier ℱ μ v f) (d : Integrable g ρ.law) :
    Integrable (fun z => f (ρ.base z) * g z) ρ.law := by
  obtain ⟨_,m⟩ := a.bound
  exact d.bdd_mul (a.meas.comp ρ.base_meas).aestronglyMeasurable (ρ.lift m)

end Multiplier

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
