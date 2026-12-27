/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionActivation

/-! # Identification and domination of both fuel losses -/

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

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {p : ℝ≥0∞} {out : Outcome} (P : Parameters)

/-- The outcome density has the physical two-body integral against every
bounded measurable test, including the true isotropic boost for either birth. -/
theorem Outlet.test (o : Outlet out) (u : Fiber p)
    {φ : Space → ℝ} (m : Measurable φ) {C : ℝ} (b : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, density P out u x * φ x) = count cap cap
      (scaledRate P.c P.q * observe out φ) (feed P u 0) (feed P u 1) := by
  obtain ⟨w,a,_⟩ := o.regular P u
  rw [density,birth_test a]
  exact (scaledRate_bound P.hc P.q).gain_test
    (fun x => mul_nonneg P.hq (accepted_range P.hc x).1)
    (feed_population P u 0) (feed_population P u 1) o.cont m b

/-- Identification of a cap marginal as an ordinary momentum density. -/
theorem Outlet.identify (o : Outlet out) (u : Fiber p) {r : Space → ℝ}
    (i : Integrable r cap) (h : ∀ φ : Space → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      count cap cap (scaledRate P.c P.q * observe out φ) (feed P u 0) (feed P u 1) =
        ∫ x, r x * φ x ∂cap) :
    density P out u =ᵐ[volume] fuelBox.indicator r := by
  have c : MeasurableSet fuelBox := measurableSet_closedBall
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (o.regular P u).2.2.finite
    ((integrable_indicator_iff c).mpr i) ?_
  intro s ms _
  let φ : Space → ℝ := s.indicator (fun _ => 1)
  have b : ∀ x, ‖φ x‖ ≤ 1 := fun x => (norm_indicator_le_norm_self _ x).trans (by simp)
  have m : Measurable φ := measurable_const.indicator ms
  have e := (o.test P u m b).trans (h φ m b)
  simp only [φ,← indicator_mul_right,mul_one,integral_indicator ms] at e
  rw [setIntegral_indicator c,e,cap,Measure.restrict_restrict ms]

/-- Exact local D loss, with its pointwise factor of the D distribution. -/
theorem loss_D (u : Fiber p) : density P takeD u =ᵐ[volume]
    fuelBox.indicator (removal cap (scaledRate P.c P.q) (feed P u 0) (feed P u 1)) := by
  have k := scaledRate_bound P.hc P.q
  have i := (feed_weight P u 0).finite
  have j := (feed_weight P u 1).finite
  apply outlet_D.identify P u (k.removal_integrable i j)
  intro φ m b
  have a := k.test (observe_measurable outlet_D.cont m) (observe_bound b)
  rw [← (a.removal_count i j).1]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [removal_eq,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [observe,takeD,pairDensity]
  ring

/-- Exact local T loss uses the transposed collision kernel. -/
theorem loss_T (u : Fiber p) : density P takeT u =ᵐ[volume]
    fuelBox.indicator
      (removal cap (scaledRate P.c P.q ∘ Prod.swap) (feed P u 1) (feed P u 0)) := by
  have k := scaledRate_bound P.hc P.q
  have i := (feed_weight P u 0).finite
  have j := (feed_weight P u 1).finite
  apply outlet_T.identify P u (k.flip.removal_integrable j i)
  intro φ m b
  have a := k.test (observe_measurable outlet_T.cont m) (observe_bound b)
  rw [← (a.removal_count i j).2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [removal_eq,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp [observe,takeT,pairDensity]
  ring

/-- Clipping cannot remove more than the entire incoming population. -/
theorem feed_le {u : Fiber p} (b : ∀ᵐ z ∂Flight.Species.μ, 0 ≤ u z) (i : Fin 6) :
    ∀ᵐ x, feed P u i x ∈ Icc 0 (u (i,x)) := by
  filter_upwards [species_ae b i,species_ae (Mild.clip_ae P.A u) i] with x p e
  rw [feed,e,Function.comp_apply,Mild.bound]
  exact ⟨le_max_right _ _,max_le (min_le_left _ _) p⟩

/-- On nonnegative fibers the loss is dominated by a fixed multiple of
the actual local population, including when the fuel ceiling is exceeded. -/
theorem loss_bound {u : Fiber p} (b : ∀ᵐ z ∂Flight.Species.μ, 0 ≤ u z)
    {k : Space × Space → ℝ} (h : BoundedPair k P.K) {i j : Fin 6}
    (e : density P out u =ᵐ[volume] fuelBox.indicator
      (removal cap k (feed P u i) (feed P u j))) :
    ∀ᵐ x, density P out u x ∈ Icc 0 (P.loss * u (i,x)) := by
  filter_upwards [e,feed_le P b i] with x hx f
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  rw [hx]
  by_cases m : x ∈ fuelBox
  · rw [indicator_of_mem m,removal,mul_comm]
    have a := h.hazard_bound (feed_weight P u j).finite x
    exact mul_le_mul ((le_abs_self _).trans (a.trans
      (mul_le_mul_of_nonneg_left (feed_mass P u j) P.nonneg.1))) f.2 f.1 P.nonneg.2.2.1
  · rw [indicator_of_notMem m]
    exact mul_nonneg P.nonneg.2.2.1 (f.1.trans f.2)

/-- One common loss constant works simultaneously for deuterium and tritium. -/
theorem losses {u : Fiber p} (b : ∀ᵐ z ∂Flight.Species.μ, 0 ≤ u z) :
    (∀ᵐ x, density P takeD u x ∈ Icc 0 (P.loss * u (0,x))) ∧
    (∀ᵐ x, density P takeT u x ∈ Icc 0 (P.loss * u (1,x))) :=
  ⟨loss_bound P b (scaledRate_bound P.hc P.q) (loss_D P u),
    loss_bound P b (scaledRate_bound P.hc P.q).flip (loss_T P u)⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
