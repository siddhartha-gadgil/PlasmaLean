/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingMean

/-! # A common pathwise allowance for kinetic tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open scoped Classical

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

def allowance (A : ℝ) (u : Transition.Jet State) (z : Book) :=
  A + ∫ t in lived z, ‖u.2.1 (travel z t)‖

theorem allowance_int (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (A : ℝ) : Integrable (allowance A u) P := by
  have := p.finite
  obtain ⟨_,m,k⟩ := regularity d h
  exact (integrable_const A).add (p.integrable _ m k).2

theorem allowance_mean (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (A : ℝ) : (∫ z, allowance A u z ∂P) =
      P.real univ * A + ∫ z, |u.2.1 z| ∂occupied D y i 0 10 := by
  have := p.finite
  obtain ⟨_,m,k⟩ := regularity d h
  unfold allowance
  rw [integral_add (integrable_const _) (p.integrable _ m k).2,integral_const,smul_eq_mul]
  simpa only [Real.norm_eq_abs] using congrArg (P.real univ * A + ·) (p.mean d m.norm k.norm)

def readout (χ : Space → ℝ) (t : I) (z : Book) := χ (particlePosition z t.val)

theorem upper (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (k : ∀ z ∈ chamber D y i 0 10, |u.1 z - χ z.2.1| ≤ A) (t : I) :
    ∀ᵐ z ∂P, readout χ t z ≤ realCorrected u t z + allowance A u z := by
  obtain ⟨_,m,j⟩ := regularity d h

  filter_upwards [p.histories,(p.equation _ h).2,(p.integrable _ m j).1] with z r a b
  have l := (abs_le.mp (k _ (r.2.2.2.2.2.1 t.val t.property))).1
  have q : along u.2.1 0 t.val z ≤ ∫ s in lived z, ‖u.2.1 (travel z s)‖ := by
    unfold along
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono_measure (Measure.restrict_mono_set _ inter_subset_right)
      (ae_of_all _ fun _ => norm_nonneg _) b.norm
  rw [readout,particlePosition,a.1,compensatedAt,allowance]
  linarith only [l,q]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
