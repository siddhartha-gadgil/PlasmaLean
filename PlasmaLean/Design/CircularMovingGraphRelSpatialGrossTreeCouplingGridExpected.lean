/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridOccupancy

/-! # Conditional drift recovers each real-time phase test mean -/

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
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The expectation of the compensated observable equals that of its
initial supplemented phase snapshot. -/
theorem real_mean (j : u ∈ tests y i) (v : I) :
    (∫ z, realCorrected u v z ∂P) = ∫ x, u.1 x ∂snapshot D y i 0 := by
  have := p.finite
  have e := p.terminal (v:=v) j MeasurableSet.univ
  have d := (p.martingale j).setIntegral_eq (first_le last) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at e d
  have k := p.marginal first (mem_univ _)
  rw [instant_first] at k
  rw [e,← d,← k,integral_map (measurable_pi_apply _).aemeasurable
    (p.regularity j).1.aestronglyMeasurable]
  simp [corrected,accrual,instant_first,along]

/-- At every real pulse time, including irrational times, test means
differ from the initial ones by the actual measured generator integral. -/
theorem real_variation (j : u ∈ tests y i) (h : t ∈ I) :
    (∫ z, u.1 (travel z t) ∂P) - (∫ x, u.1 x ∂snapshot D y i 0) =
      ∫ x, u.2.1 x ∂occupied D y i 0 t := by
  obtain ⟨c,m,k⟩ := p.regularity j
  have e : realCorrected u ⟨t,h⟩ =ᵐ[P] fun z => u.1 (travel z t) - along u.2.1 0 t z :=
    (p.real_value j).mono fun _ v => v.1 _
  have d := p.real_mean j ⟨t,h⟩
  rw [integral_congr_ae e,integral_sub (p.real_test_int h c) (p.along_int m k _ _),
    p.prefix_mean m k h] at d
  linarith only [d]

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
