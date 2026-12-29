/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftWindow

/-! # Covariation under an elementary predictable multiplier -/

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

theorem gain_equal (a : v ≤ w) (b : s ≤ t) (c : ¬max v s ≤ min w t)
    (f : Ω → ℝ) (X : I → Ω → ℝ) :
    gain X f s t w = gain X f s t v := by
  by_cases d : s ≤ w
  · have r : t ≤ v :=
      le_of_not_ge fun e => c (le_min (max_le a d) (max_le e b))
    simp only [gain,min_eq_right r,min_eq_right (r.trans a),
      min_eq_right (b.trans r),min_eq_right ((b.trans r).trans a)]
  have r := le_of_not_ge d
  simp only [gain,min_eq_left r,min_eq_left (a.trans r),
    min_eq_left (r.trans b),min_eq_left ((a.trans r).trans b),sub_self,mul_zero]

theorem Covariation.gain [IsFiniteMeasure μ] (p : Covariation ρ ℱ X Y g)
    (a : s ≤ t) (d : Multiplier ℱ μ s f) :
    Covariation ρ ℱ (Stochastic.gain X f s t) Y (ρ.held f s t * g) := by
  refine ⟨p.left.gain a d,p.right,TimeLaw.held_int d t p.integrable,?_⟩
  intro v w b h m
  rw [ρ.held_overlap]
  by_cases c : max v s ≤ min w t
  · have l := p.nested (le_max_left v s) c (min_le_left w t)
      ((m.later (le_max_left _ _)).mul (d.later (le_max_right _ _)))
    apply Eq.trans _ l
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    have e := congrFun (gain_change c f X) z
    simp only [Pi.sub_apply,Pi.mul_apply] at e
    simp only [cross,e,Pi.mul_apply]
    ring
  have e : ρ.span (max v s) (min w t) = ∅ := by
    unfold TimeLaw.span
    rw [Ioc_eq_empty_of_le (show (min w t).val ≤ (max v s).val from le_of_not_ge c)]
    exact preimage_empty
  simp [gain_equal b a c f X,e]

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
