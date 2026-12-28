/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinPaired

/-! # The common measured mass and first velocity discrepancy -/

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

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

theorem Complete.finite_comparison (q : Complete h a P) :
    IsFiniteMeasure (comparison a P) := by
  let := q.finite_coupling
  unfold comparison
  infer_instance

theorem Complete.total (q : Complete h a P) :
    (comparison a P).real univ = occupancy D y i h := by
  have w := q.marked_law
  have m : Measurable (fun z : Event => (y.u i).moment h z.1 z.2) := by
    simp_rw [← w.mass]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp w.meas).ennreal_toReal
  have n (z : Event) : 0 ≤ (y.u i).moment h z.1 z.2 := by
    rw [← w.mass]
    exact ENNReal.toReal_nonneg
  have b : (comparison a P).real univ = (phaseLaw D (cloud y i h)).real univ := by
    rw [← q.right_marginal,measureReal_def,measureReal_def,Measure.snd_apply MeasurableSet.univ,
      preimage_univ]
  rw [b,measureReal_def,phaseLaw,Measure.bind_apply MeasurableSet.univ
    (fibre_meas w).aemeasurable,occupancy,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ n)
    m.aestronglyMeasurable]
  simp_rw [fibre,Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    preimage_univ,w.real_mass]

theorem Complete.error_int (q : Complete h a P) : Integrable error (comparison a P) := by
  let := q.finite_comparison
  apply (integrable_const (2*δ)).mono' error_meas.aestronglyMeasurable
  filter_upwards [q.support] with z u
  rw [Real.norm_of_nonneg (show 0 ≤ error z from norm_nonneg _)]
  exact u.2

theorem Complete.square_int (q : Complete h a P) :
    Integrable (fun z => error z^2) (comparison a P) := by
  let := q.finite_comparison
  apply (integrable_const ((2*δ)^2)).mono' (error_meas.pow_const 2).aestronglyMeasurable
  filter_upwards [q.support] with z u
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) u.2 _

theorem Paired.linear (q : Paired h a P) (k : 0 < δ) :
    (∫ z, error z ∂comparison a P) ≤ δ * occupancy D y i h := by
  let := q.finite_comparison
  have e := integral_mono ((q.error_int).const_mul (2*δ))
    (q.square_int.add (integrable_const (δ^2)))
    (fun z => show 2*δ*error z ≤ error z^2 + δ^2 by nlinarith [sq_nonneg (error z - δ)])
  simp only [Pi.add_apply] at e
  rw [integral_const_mul,integral_add q.square_int (integrable_const _),
    integral_const,smul_eq_mul,q.total,q.squared] at e
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
  linarith [q.action.2]

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
