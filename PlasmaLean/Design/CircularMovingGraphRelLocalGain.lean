/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalHazard

/-! # Finite gain measures from arbitrary local incident populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

variable {μ ν : Measure Space} {k : Space × Space → ℝ}
    {f g f' g' : Space → ℝ} {M : ℝ} {out : Space × Space → Direction → Space}

/-- A local physical particle density relative to a chosen momentum measure.
The reference may be Lebesgue measure or its restriction to a fixed cap. -/
structure Population (μ : Measure Space) (f : Space → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ᵐ p ∂μ, 0 ≤ f p
  finite : Integrable f μ

/-- Product gain as a measure in laboratory momentum. Its definition uses
the true two-body output and isotropic emission, without a density ansatz. -/
def gain (μ ν : Measure Space) (k : Space × Space → ℝ)
    (out : Space × Space → Direction → Space) (f g : Space → ℝ) :=
  Emitter.cloud ((μ.prod ν).prod isotropic) (Function.uncurry out)
    (fun y => pairDensity k f g y.1)

/-- The lifted event weight is integrable with respect to both incoming
momenta and the independent direction variable. -/
theorem BoundedPair.lift_integrable (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν) :
    Integrable (fun y : Draw => pairDensity k f g y.1) ((μ.prod ν).prod isotropic) := by
  simpa only [mul_one] using
    (h.integrable i j).mul_prod (integrable_const (μ := isotropic) (1:ℝ))

/-- Finiteness of either product channel without a phase density bound. -/
theorem BoundedPair.gain_finite (h : BoundedPair k M)
    (i : Integrable f μ) (j : Integrable g ν) :
    IsFiniteMeasure (gain μ ν k out f g) := by
  have a := h.lift_integrable i j
  have fin : IsFiniteMeasure (((μ.prod ν).prod isotropic).withDensity
      (fun y : Draw => ENNReal.ofReal (pairDensity k f g y.1))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have bound := ofReal_integral_eq_lintegral_ofReal a.norm
      (ae_of_all _ fun _ => norm_nonneg _)
    refine lt_of_le_of_lt ?_ (bound.symm.trans_lt ENNReal.ofReal_lt_top)
    exact lintegral_mono (fun _ => ENNReal.ofReal_le_ofReal (le_abs_self _))
  exact Measure.isFiniteMeasure_map _ _

/-- An arbitrary bounded measurable gain observable equals its incident
pair integral with the emission direction averaged at fixed momenta. -/
theorem BoundedPair.gain_test [SFinite μ] [SFinite ν] (h : BoundedPair k M)
    (pos : ∀ p, 0 ≤ k p) (i : Population μ f) (j : Population ν g)
    (co : Continuous (Function.uncurry out)) {φ : Space → ℝ} (mf : Measurable φ)
    {C : ℝ} (b : ∀ p, ‖φ p‖ ≤ C) :
    (∫ p, φ p ∂gain μ ν k out f g) = count μ ν (k * observe out φ) f g := by
  have m : Measurable (pairDensity k f g) :=
    h.meas.mul ((i.meas.comp measurable_fst).mul (j.meas.comp measurable_snd))
  have p : ∀ᵐ y ∂μ.prod ν, 0 ≤ pairDensity k f g y := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae i.nonneg,
      Measure.quasiMeasurePreserving_snd.ae j.nonneg] with y hy hz
    exact mul_nonneg (pos y) (mul_nonneg hy hz)
  have r : Integrable (fun y : Draw => φ (Function.uncurry out y) * pairDensity k f g y.1)
      ((μ.prod ν).prod isotropic) := (h.lift_integrable i.finite j.finite).bdd_mul
    (mf.comp co.measurable).aestronglyMeasurable
    (ae_of_all _ fun y => b (Function.uncurry out y))
  rw [gain,Emitter.cloud_test (b := fun y : Draw => pairDensity k f g y.1)
    co.measurable (m.comp measurable_fst)
    (Measure.quasiMeasurePreserving_fst.ae p) mf,integral_prod _ r,count]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Function.uncurry_apply_pair,integral_mul_const,observe,Pi.mul_apply,pairDensity]
  ring

/-- Exact mass of a product gain, so neither product count can be chosen
independently of the two removed fuel counts. -/
theorem BoundedPair.gain_count [SFinite μ] [SFinite ν] (h : BoundedPair k M)
    (pos : ∀ p, 0 ≤ k p) (i : Population μ f) (j : Population ν g)
    (co : Continuous (Function.uncurry out)) :
    (gain μ ν k out f g).real univ = count μ ν k f g := by
  have a := h.gain_test pos i j co (φ := fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp)
  have e : observe out (fun _ => 1) = 1 := by
    ext p
    simp [observe]
  simpa only [e,mul_one,integral_const,smul_eq_mul] using a

/-- Variation bound for the complete gain measure, tested against every
measurable observable of norm at most one. -/
theorem BoundedPair.gain_lipschitz [SFinite μ] [SFinite ν] (h : BoundedPair k M)
    (pos : ∀ p, 0 ≤ k p) (i : Population μ f) (j : Population ν g)
    (i' : Population μ f') (j' : Population ν g')
    (co : Continuous (Function.uncurry out)) {φ : Space → ℝ} (mf : Measurable φ)
    (b : ∀ p, ‖φ p‖ ≤ 1) :
    ‖(∫ p, φ p ∂gain μ ν k out f g) - ∫ p, φ p ∂gain μ ν k out f' g'‖ ≤
      pairError μ ν M f g f' g' := by
  have a := h.test (observe_measurable co mf) (observe_bound b)
  rw [mul_one] at a
  rw [h.gain_test pos i j co mf b,h.gain_test pos i' j' co mf b]
  exact a.count_lipschitz i.finite j.finite i'.finite j'.finite

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
