/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeFrameContinuity

/-! # Product tests identify a prescribed smooth spatial moment -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {U : Set (Space × Mark)} {φ ψ : Space → ℝ}

theorem sighting_readout (y : SI.System W) (i : Fin 4)
    (l : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p)
    (f : GateTest φ) (g : GateTest ψ) (t : ℝ) (x : Space) :
    (∫ z, readout φ ψ z ∂sighting (cloud y i h) t x) =
      φ x * (y.u i).moment (h*ψ) t x := by
  have k : ∀ t x, ∀ᵐ p ∂cap (y.u i).R, 0 ≤ part (y.u i).f h t x p := by
    intro t x
    filter_upwards [(y.u i).bd t x] with p b
    exact mul_nonneg (n p) b.1.1
  rw [sighting,integral_map measurable_prodMk_left.aemeasurable
    (readout_cont f g).aestronglyMeasurable]
  change (∫ m : Mark, φ x * ψ m.2 ∂(capMass (y.u i).R (part (y.u i).f h) (t,x)).map
    (Prod.mk i)) = _
  rw [integral_const_mul,integral_map (f := fun m : Mark => ψ m.2) measurable_prodMk_left.aemeasurable
    (g.smooth.continuous.comp continuous_snd).aestronglyMeasurable]
  change φ x * (∫ p, ψ p ∂capMass (y.u i).R (part (y.u i).f h) (t,x)) = _
  rw [cap_test ((y.u i).parts l) k,Capped.moment,PhaseMoment.mean]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [part,smul_eq_mul,Pi.mul_apply]
  ring

theorem observed_readout (D : Set Space) (y : SI.System W) (i : Fin 4)
    (l : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p)
    (f : GateTest φ) (g : GateTest ψ) (t : ℝ) :
    (∫ z, readout φ ψ z ∂Splice.observed D (cloud y i h) t) =
      Clock.value D (Current.fixed φ) ((y.u i).moment (h*ψ)) t := by
  have q : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i l n
  have w : ∀ p, 0 ≤ (h*ψ) p := fun p => mul_nonneg (n p) (g.range _).1
  have z := weighted_law y i (l.mul g.smooth) w
  have v : Measurable ((y.u i).moment (h*ψ) t) :=
    ((y.u i).parts (l.mul g.smooth)).meas_mean.comp measurable_prodMk_left
  have a : ∀ μ : Measure (Space × Mark), 0 ≤ᵐ[μ] readout φ ψ :=
    fun μ => ae_of_all _ fun _ => (readout_mem f g _).1
  rw [Splice.observed,integral_eq_lintegral_of_nonneg_ae (a _)
    (readout_cont f g).aestronglyMeasurable,
    Measure.lintegral_bind (sighting_meas q t).aemeasurable
      (readout_cont f g).measurable.ennreal_ofReal.aemeasurable,Clock.value]
  change _ = ∫ x in D, φ x * (y.u i).moment (h*ψ) t x
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x => φ x * (y.u i).moment (h*ψ) t x) _ (f.smooth.continuous.measurable.mul v).aestronglyMeasurable]
  · congr 1
    apply lintegral_congr
    intro x
    have := q.finite (t,x)
    have : IsFiniteMeasure (sighting (cloud y i h) t x) := by unfold sighting; infer_instance
    have a' : Integrable (readout φ ψ) (sighting (cloud y i h) t x) := by
      apply Integrable.of_bound (readout_cont f g).aestronglyMeasurable 1
      filter_upwards with m
      rw [Real.norm_of_nonneg (readout_mem f g m).1]
      exact (readout_mem f g m).2
    rw [← ofReal_integral_eq_lintegral_ofReal a' (a _),sighting_readout y i l n f g]
  filter_upwards with x
  exact mul_nonneg (f.range x).1 ((z.mass (t,x)) ▸ measureReal_nonneg)


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
