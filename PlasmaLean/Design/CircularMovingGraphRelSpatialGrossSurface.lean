/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossAmount

/-! # The absolute angular integral equals the physical phase flux -/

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


namespace Gross

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

variable (X : Angle → Space) (i : Fin 4) (w : Space → ℝ)

/-- The absolute pairing with the physical velocity is taken at each
momentum before forming the angular surface integral. -/
def rateAt (q : Angle) (μ : Measure Space) :=
  ∫ p, |w p| * |⟪SI.speed i p,normal X q⟫| ∂μ

theorem rate_eq (q : Angle) {t : ℝ} (ht : t ∈ I) :
    (∫ p, integrand x X i w (q,t,p)) = rateAt X i w q (phase x i t) := by
  have h : Continuous (fun p : Space => density x i (t,p)) := (density_cont x i).comp (continuous_const.prodMk continuous_id
    : Continuous (fun p : Space => (t,p)))
  rw [rateAt,phase,integral_withDensity_eq_integral_toReal_smul
    h.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [integrand,abs_of_nonneg (density_nonneg x i ht p),
    ENNReal.toReal_ofReal (density_nonneg x i ht p),smul_eq_mul]

theorem surface (c : ContDiff ℝ 2 X) (h : Continuous w)
    {J : Set ℝ} (m : MeasurableSet J) (sub : J ⊆ I) :
    amount x X i w J =
      ∫ q in angles, ∫ t in J, rateAt X i w q (phase x i t) := by
  have f := integrable x X i w c h m
  rw [IntegrableOn,window,Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.volume_eq_prod (α:=ℝ) (β:=Space),← Measure.prod_restrict,Measure.restrict_univ] at f
  rw [amount,window,Measure.volume_eq_prod,← Measure.prod_restrict,
    Measure.volume_eq_prod (α:=ℝ) (β:=Space),← Measure.prod_restrict,Measure.restrict_univ,
    integral_prod _ f]
  apply integral_congr_ae
  filter_upwards [f.prod_right_ae] with q hq
  rw [integral_prod _ hq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem m] with t ht
  exact rate_eq x X i w q (sub ht)

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
