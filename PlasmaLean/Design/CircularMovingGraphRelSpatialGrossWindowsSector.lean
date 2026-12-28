/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsRecord

/-! # Velocity localization for a momentum weight -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}

/-- The condition is imposed only where the weight is nonzero. -/
def Around (i : Fin 4) (w : Space → ℝ) (v : Space) (δ : ℝ) :=
  ∀ p, w p ≠ 0 → ‖SI.speed i p-v‖ ≤ δ

theorem supported (y : SI.System W) (i : Fin 4) (a : ContDiff ℝ ∞ w) (z : ℝ × Space) :
    ∀ᵐ m ∂conditional (cloud y i w) z, m.1 = i ∧ w m.2 ≠ 0 := by
  have b : MeasurableSet {m : Mark | m.1 = i ∧ w m.2 ≠ 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun (a.continuous.measurable.comp measurable_snd) measurable_const).compl
  apply Measure.ae_smul_measure
  apply (ae_map_iff measurable_prodMk_left.aemeasurable b).mpr
  have m : Measurable (part (y.u i).f w z.1 z.2) :=
    ((y.u i).parts a).meas.comp (measurable_const.prodMk measurable_id)
  apply (ae_withDensity_iff m.ennreal_ofReal).mpr
  filter_upwards with p k
  exact ⟨rfl,fun h => k (by simp [part,h])⟩

theorem Around.sector (k : Around i w v δ) (y : SI.System W) (a : ContDiff ℝ ∞ w)
    (z : ℝ × Space) :
    ∀ᵐ m ∂conditional (cloud y i w) z, ‖transportVelocity m-v‖ ≤ δ := by
  filter_upwards [supported y i a z] with m h
  rw [transportVelocity,h.1]
  exact k _ h.2

theorem Around.expected (k : Around i w v δ) (y : SI.System W) (a : ContDiff ℝ ∞ w)
    {z : ℝ × Space} {u : Space} (b : ObservationAt (cloud y i w) z u) :
    ‖u-v‖ ≤ δ := by
  let := b.probability
  have j : Integrable transportVelocity (conditional (cloud y i w) z) :=
    (integrable_const SI.light).mono' measurable_transportVelocity.aestronglyMeasurable
      (ae_of_all _ speed_cap)
  have l := norm_integral_le_of_norm_le (integrable_const δ) (k.sector y a z)
  rw [← b.expected]
  simpa only [integral_sub j (integrable_const v),integral_const,
    probReal_univ,one_smul] using l

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
