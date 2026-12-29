/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLevyEuler

/-! # The response of a past event under the conditional characteristic function -/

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
namespace Levy

variable {c : ℝ} {n j : ℕ} {a b : I}

def test (X : I → Ω → ℝ) (v t : I) (E : Set Ω) :=
  E.indicator (fun z => osc (X t z - X v z))

def response (μ : Measure Ω) (X : I → Ω → ℝ) (v t : I) (E : Set Ω) :=
  ∫ z, test X v t E z ∂μ

theorem Law.test_weight (p : Law μ ℱ X c) (m : MeasurableSet[ℱ v] E) (e : v ≤ t) :
    Weight ℱ t (test X v t E) := by
  constructor
  · have r : Continuous osc := by unfold osc; fun_prop
    have d : Measurable[ℱ t] (fun z => X t z - X v z) :=
      (p.process.adapted.stronglyAdapted t).measurable.sub
        ((p.process.adapted.stronglyAdapted v).mono (ℱ.mono e)).measurable
    exact (r.measurable.comp d).indicator (ℱ.mono e _ m)
  intro z
  by_cases a : z ∈ E <;> simp [test,a]

theorem test_step (X : I → Ω → ℝ) (v s t : I) (E : Set Ω) :
    test X v t E = fun z => test X v s E z * osc (X t z - X s z) := by
  funext z
  by_cases a : z ∈ E
  · simp only [test,indicator_of_mem a,← osc_add]
    congr 1
    ring
  simp [test,a]

theorem response_zero (μ : Measure Ω) (X : I → Ω → ℝ) (v : I)
    (m : MeasurableSet E) : response μ X v v E = (μ.real E:ℂ) := by
  simp [response,test,osc,integral_indicator m]

variable [IsFiniteMeasure μ]

theorem Law.response_step (p : Law μ ℱ X c) (m : MeasurableSet[ℱ v] E)
    (e : v ≤ s) (d : s ≤ t) :
    ‖response μ X v t E - (((1-c*(t.val-s.val)/2):ℝ):ℂ) * response μ X v s E‖ ≤
      ∫ z, ‖err (X t z - X s z)‖ ∂μ := by
  unfold response
  rw [test_step X v s t E]
  exact p.one_step d (p.test_weight m e)

end Levy

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
