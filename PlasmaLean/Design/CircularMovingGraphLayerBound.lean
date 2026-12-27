/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMomentIntegral

/-! # Maxwellian mass near a boundary at velocity-dependent distance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Filter Topology Fields MeasureTheory Liouville Metric
open scoped ENNReal

/-- Phase points whose distance to the complement is at most d times speed. -/
def layer (D : Set Space) (d : ℝ) :=
  {z : Phase | loc z ∈ D ∧ infDist (loc z) Dᶜ ≤ d * ‖vel z‖}

variable {D : Set Space} {β A d : ℝ}

private theorem rectangle_measurable (md : MeasurableSet D) (d : ℝ) :
    MeasurableSet {y : Space × Space | y.1 ∈ D ∧ infDist y.1 Dᶜ ≤ d * ‖y.2‖} :=
  (measurable_fst md).inter (isClosed_le ((continuous_infDist_pt _).comp continuous_fst)
    (continuous_const.mul continuous_snd.norm)).measurableSet

/-- The layer is measurable for an arbitrary measurable spatial set. -/
theorem layer_measurable (md : MeasurableSet D) (d : ℝ) : MeasurableSet (layer D d) :=
  (split_preserving false (velocity_total (β := 1) one_pos false).1).measurable
    (rectangle_measurable md d)

/-- Integrating the inner shell estimate over each velocity slice gives
a bound linear in d, with one additional speed moment. -/
theorem layer_bound (pb : 0 < β) (en : Bool) (md : MeasurableSet D)
    (shell : ∀ r : ℝ, 0 ≤ r →
      volume {x | x ∈ D ∧ infDist x Dᶜ ≤ r} ≤ ENNReal.ofReal (A*r))
    (pa : 0 ≤ A) (hd : 0 ≤ d) :
    ensemble (Liouville.weight β en) (layer D d) ≤
      ENNReal.ofReal (A*d) * ∫⁻ v, ENNReal.ofReal ‖v‖ ∂velocityLaw β en := by
  have fin := (velocity_total pb en).1
  let _ : IsFiniteMeasure (velocityLaw β en) := ⟨lt_top_iff_ne_top.mpr fin⟩
  have eq := (split_preserving en fin).measure_preimage (rectangle_measurable md d).nullMeasurableSet
  refine eq.trans_le ?_
  rw [Measure.prod_apply_symm (rectangle_measurable md d),
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← ENNReal.ofReal_mul (mul_nonneg pa hd),mul_assoc]
  exact shell (d * ‖v‖) (mul_nonneg hd (norm_nonneg _))

private theorem velocity_envelope (pb : 0 < β) (en : Bool) (v : Space) :
    Liouville.weight β en (‖v‖^2) * ENNReal.ofReal ‖v‖ ≤
      ENNReal.ofReal (1 + (β/2)⁻¹) * Liouville.weight (β/2) en (‖v‖^2) := by
  have h := Real.add_one_le_exp (β/2 * ‖v‖^2)
  have pp := half_pos pb
  have p : 0 < (1 + (β/2)⁻¹) := by positivity
  have le : ‖v‖ ≤ (1 + (β/2)⁻¹) * Real.exp (β/2 * ‖v‖^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h p.le)
    rw [add_mul,one_mul,mul_add,← mul_assoc,inv_mul_cancel₀ pp.ne']
    nlinarith [sq_nonneg (‖v‖-1),inv_pos.mpr pp,mul_nonneg pp.le (sq_nonneg ‖v‖)]
  let g : ℝ := if en then ‖v‖^2 else 1
  have pg : 0 ≤ g := by unfold g; split <;> positivity
  unfold Liouville.weight
  rw [← ENNReal.ofReal_mul (mul_nonneg pg (Real.exp_pos _).le),← ENNReal.ofReal_mul p.le]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left le (mul_nonneg pg (Real.exp_pos _).le)).trans_eq ?_
  rw [show -(β/2)*‖v‖^2 = -β*‖v‖^2 + β/2*‖v‖^2 by ring,Real.exp_add]
  unfold g
  ring

/-- Both particle-weighted and energy-weighted first speed moments are
finite. A Maxwellian with half the inverse temperature absorbs the speed. -/
theorem velocity_first_finite (pb : 0 < β) (en : Bool) :
    (∫⁻ v, ENNReal.ofReal ‖v‖ ∂velocityLaw β en) ≠ ⊤ := by
  let c := ENNReal.ofReal (1 + (β/2)⁻¹)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show c ≠ ⊤ from ENNReal.ofReal_ne_top)
    (velocity_total (half_pos pb) en).1) ?_
  have mw (b : ℝ) : Measurable (fun v : Space => Liouville.weight b en (‖v‖^2)) :=
    (measurable_weight b en).comp (show Measurable (fun v : Space => ‖v‖^2) by fun_prop)
  rw [velocityLaw,lintegral_withDensity_eq_lintegral_mul _
    (mw β) (by fun_prop),
    velocityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← lintegral_const_mul _ (mw (β/2))]
  exact lintegral_mono (velocity_envelope pb en)

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
