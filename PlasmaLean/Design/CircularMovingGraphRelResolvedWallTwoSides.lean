/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingTransport

/-! # Asymmetric errors for the stopped kinetic equation -/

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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

/-- Only a lower comparison is needed to control the readout. -/
theorem majorizes (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (k : ∀ z ∈ chamber D y i 0 10, χ z.2.1 ≤ u.1 z + A) (t : I) :
    ∀ᵐ z ∂P, readout χ t z ≤ realCorrected u t z + allowance A u z := by
  obtain ⟨_, m, j⟩ := regularity d h
  filter_upwards [p.histories, (p.equation _ h).2, (p.integrable _ m j).1] with z r a b
  have l := k _ (r.2.2.2.2.2.1 t.val t.property)
  have q : along u.2.1 0 t.val z ≤ ∫ s in lived z, ‖u.2.1 (travel z s)‖ := by
    unfold along
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono_measure (Measure.restrict_mono_set _ inter_subset_right)
      (ae_of_all _ fun _ => norm_nonneg _) b.norm
  rw [readout, particlePosition, a.1, compensatedAt, allowance]
  linarith only [l, q]

/-- An upper comparison suffices at entry, possibly with a different function. -/
theorem entry_price (p : Process D y i P) (d : Regular D) (c : Continuous χ)
    (h : u ∈ tests y i)
    (k : ∀ z ∈ chamber D y i 0 10, u.1 z ≤ χ z.2.1 + A) (t : I) :
    (∫ z, realCorrected u t z + allowance A u z ∂P) ≤
      (∫ z, χ z.2.1 ∂incoming D y i 0 10) +
      2 * A * (incoming D y i 0 10).real univ + ∫ z, |u.2.1 z| ∂occupied D y i 0 10 := by
  have := p.finite
  have := incoming_finite d y i 0 10
  have r := compact d y i 0 10
  have q := incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)
  have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
  have b : (∫ z, u.1 z ∂incoming D y i 0 10) ≤ ∫ z, χ z.2.1 + A ∂incoming D y i 0 10 := by
    refine integral_mono_ae (compact_int r q (regularity d h).1)
      (compact_int r q (g.add continuous_const)) ?_
    filter_upwards [q] with z l
    exact k _ l
  rw [integral_add (compact_int r q g) (integrable_const A), integral_const, smul_eq_mul] at b
  rw [integral_add ((p.equation _ h).1.integrable t) (p.allowance_int d h A),
    p.corrected_mean d h t, p.allowance_mean d h A, p.mass]
  linarith only [b]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
