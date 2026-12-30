/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStoppingEstimate

/-! # Active particles at an arbitrary observation time -/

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

theorem active_bound (p : Process D y i P) (d : Regular D) (c : Continuous χ)
    (n : ∀ x ∈ closure D, 0 ≤ χ x)
    (h : u ∈ tests y i)
    (k : ∀ z ∈ chamber D y i 0 10, |u.1 z - χ z.2.1| ≤ A) (t : ℝ) (l : t ∈ I) :
    (∫ z, χ z.2.1 ∂sample D y i t) ≤
      (∫ z, χ z.2.1 ∂incoming D y i 0 10) +
      2*A*(incoming D y i 0 10).real univ + ∫ z, |u.2.1 z| ∂occupied D y i 0 10 := by
  have := p.finite
  have := sample_finite d y i t
  let a : I := ⟨t,l⟩
  have q := p.upper d h k a
  have n' := p.readout_nonneg n a
  have g : Continuous (fun z : State => χ z.2.1) := c.comp (continuous_fst.comp continuous_snd)
  have b := compact_int (compact d y i 0 10) (sample_inside d y i l) g
  have v : Measurable (fun z : Book => travel z t) :=
    recovered_meas.comp measurable_prodMk_right
  have j := ((p.equation _ h).1.integrable a).add (p.allowance_int d h A)
  refine le_trans ?_ (p.estimate d c h k a)
  rw [← p.active t l] at b ⊢
  rw [integral_map v.aemeasurable g.measurable.aestronglyMeasurable]
  apply le_trans (integral_mono_ae (b.comp_measurable v) j.restrict (ae_restrict_of_ae q))
  apply setIntegral_le_integral j
  filter_upwards [n',q] with z e f
  exact e.trans f

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
