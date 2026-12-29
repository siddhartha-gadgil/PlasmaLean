/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingLiftStopped

/-! # Intersection of deterministic time windows and one held coefficient -/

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

def TimeLaw.held (ρ : TimeLaw μ Z) (f : Ω → ℝ) (s t : I) : Z → ℝ :=
  (ρ.span s t).indicator (f ∘ ρ.base)

theorem TimeLaw.overlap (ρ : TimeLaw μ Z) (s t v w : I) :
    ρ.span v w ∩ ρ.span s t = ρ.span (max v s) (min w t) := by
  ext z
  change ρ.stamp z ∈ Ioc v.val w.val ∧ ρ.stamp z ∈ Ioc s.val t.val ↔
    ρ.stamp z ∈ Ioc (max v.val s.val) (min w.val t.val)
  simp only [mem_Ioc,max_lt_iff,le_min_iff]
  tauto

theorem TimeLaw.held_overlap (ρ : TimeLaw μ Z) (s t v w : I) (g : Z → ℝ) (f h : Ω → ℝ) :
    (∫ z in ρ.span v w, h (ρ.base z) * (ρ.held f s t * g) z ∂ρ.law) =
      ∫ z in ρ.span (max v s) (min w t), (h*f) (ρ.base z) * g z ∂ρ.law := by
  have e : (fun z => h (ρ.base z) * (ρ.held f s t * g) z) =
      (ρ.span s t).indicator (fun z => (h*f) (ρ.base z) * g z) := by
    ext z
    by_cases a : z ∈ ρ.span s t <;> simp [TimeLaw.held,a,mul_assoc]
  rw [e,setIntegral_indicator (ρ.span_meas s t),ρ.overlap]

theorem TimeLaw.held_int (a : Multiplier ℱ μ s f) (t : I) (d : Integrable g ρ.law) :
    Integrable (ρ.held f s t * g) ρ.law := by
  have e : ρ.held f s t * g = (ρ.span s t).indicator (fun z => f (ρ.base z) * g z) := by
    ext z
    by_cases h : z ∈ ρ.span s t <;> simp [TimeLaw.held,h]
  rw [e]
  exact (a.lifted d).indicator (ρ.span_meas s t)

theorem gain_change (c : max v s ≤ min w t)
    (f : Ω → ℝ) (X : I → Ω → ℝ) :
    gain X f s t w - gain X f s t v = f * (X (min w t) - X (max v s)) := by
  have d := (max_le_iff.mp (le_min_iff.mp c).1).2
  have e := (max_le_iff.mp (le_min_iff.mp c).2).1
  rw [gain,gain,min_eq_right d,min_eq_left e]
  rcases le_total s v with r|r
  · rw [min_eq_right r,max_eq_left r]
    ring
  rw [min_eq_left r,max_eq_right r]
  ring

end Stochastic

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
