/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTwoSides

/-! # Separate spatial tests for arrival and entry -/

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

/-- With a lower test χ and an entry majorant ψ the same cost bounds
the full marginal at any time and the mass reaching a specified set. -/
theorem sandwich (p : Process D y i P) (d : Regular D)
    (c : Continuous χ) (f : Continuous ψ) (n : ∀ x, 0 ≤ χ x)
    (h : u ∈ tests y i)
    (j₁ : ∀ z ∈ chamber D y i 0 10, χ z.2.1 ≤ u.1 z + A)
    (j₂ : ∀ z ∈ chamber D y i 0 10, u.1 z ≤ ψ z.2.1 + A) :
    let budget := (∫ z, ψ z.2.1 ∂incoming D y i 0 10) +
      2 * A * (incoming D y i 0 10).real univ + ∫ z, |u.2.1 z| ∂occupied D y i 0 10
    (∀ t ∈ I, (∫ z, χ z.2.1 ∂Kinetic.snapshot D y i t) ≤ budget) ∧
    ∀ U : Set Space, (∀ x ∈ U, 1 ≤ χ x) →
      P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤ budget := by
  have := p.finite
  intro budget
  constructor
  · intro t l
    have := snapshot_finite d y i t
    let a : I := ⟨t, l⟩
    have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
    have j := compact_int (compact d y i 0 10) (snapshot_inside d y i l) g
    have v : Measurable (fun z : Book => travel z t) :=
      recovered_meas.comp measurable_prodMk_right
    have r := j
    rw [← p.snapshot t l] at r
    have h' : (∫ z, χ z.2.1 ∂Kinetic.snapshot D y i t) ≤
        (∫ z, ψ z.2.1 ∂incoming D y i 0 10) +
        2 * A * (incoming D y i 0 10).real univ + ∫ z, |u.2.1 z| ∂occupied D y i 0 10 := by
      refine le_trans ?_ (p.entry_price d f h j₂ a)
      rw [← p.snapshot t l, integral_map v.aemeasurable g.measurable.aestronglyMeasurable]
      exact integral_mono_ae (r.comp_measurable v)
        (((p.equation _ h).1.integrable a).add (p.allowance_int d h A)) (p.majorizes d h j₁ a)
    exact h'
  intro U w
  let b : I := ⟨10, by norm_num [I]⟩
  refine le_trans ?_ (p.entry_price d f h j₂ b)
  refine Stopping.contact (X := readout χ) (p.equation _ h).1
    (p.allowance_int d h A) (fun t => t.property.2) ?_ (p.readout_nonneg (fun x _ => n x) b)
    (p.majorizes d h j₁) ?_ ?_
  · intro t
    exact c.measurable.comp (p.adapted t).measurable.snd.fst
  · filter_upwards [p.histories] with z r
    exact c.comp (continuousOn_iff_continuous_domRestrict.mp r.1).snd.fst
  · exact ae_of_all _ fun z ⟨t, j, r⟩ => ⟨⟨t, j⟩, w _ r⟩

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
