/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryAngular

/-! # Integrable singular angular weights for the physical populations -/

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

variable {ρ : Measure Space} {m θ t : ℝ}

/-- The three-dimensional singular majorant in the angular test estimate. -/
def invSquare (p : Space) : ℝ := 1 / ‖p‖^2

/-- Measurability includes the assigned value zero at the origin. -/
theorem invSquare_measurable : Measurable invSquare := by
  unfold invSquare
  fun_prop

/-- Outside the unit ball the majorant is bounded by one. -/
theorem invSquare_le {p : Space} (h : 1 ≤ ‖p‖) : ‖invSquare p‖ ≤ 1 := by
  rw [invSquare,Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (one_le_pow₀ h) (by positivity)

/-- Any bounded reweighting preserves finiteness of the inverse square moment. -/
theorem invSquare_density (ig : Integrable invSquare ρ) {w : Space → ℝ}
    (mw : Measurable w) {C : ℝ} (b : ∀ᵐ p ∂ρ, ‖w p‖ ≤ C) :
    Integrable invSquare (ρ.withDensity (fun p => ENNReal.ofReal (w p))) := by
  rw [integrable_withDensity_iff_integrable_smul' mw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ig.bdd_smul C mw.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards [b] with p hp
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal']
  exact max_le (le_trans (le_abs_self _) hp) ((norm_nonneg _).trans hp)

/-- Continuous density near zero suffices. No global supremum is needed. -/
theorem invSquare_continuous {w : Space → ℝ} (c : Continuous w)
    (fin : IsFiniteMeasure (volume.withDensity (fun p => ENNReal.ofReal (w p)))) :
    Integrable invSquare (volume.withDensity (fun p => ENNReal.ofReal (w p))) := by
  let s := ball (0:Space) 1
  have ms : MeasurableSet s := measurableSet_ball
  obtain ⟨C,b⟩ := (isCompact_closedBall (0:Space) 1).exists_bound_of_continuousOn
    c.continuousOn
  rw [← integrableOn_univ, ← union_compl_self s, integrableOn_union]
  constructor
  · rw [IntegrableOn, restrict_withDensity ms]
    refine invSquare_density (AngleTest.majorant 1 1) c.measurable (C := C) ?_
    filter_upwards [ae_restrict_mem ms] with p hp
    exact b p (ball_subset_closedBall hp)
  · refine IntegrableOn.of_bound (measure_lt_top _ _)
      invSquare_measurable.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem ms.compl] with p hp
    exact invSquare_le (not_lt.mp (fun h => hp (mem_ball_zero_iff.mpr h)))

/-- Each calibrated density, including the time-dependent electron mixture. -/
theorem invSquare_profile {cap : ℝ} (p : Profile m cap) :
    Integrable invSquare p.law :=
  invSquare_continuous p.window.smooth.continuous
    (inferInstance : IsFiniteMeasure p.law)

/-- The uncut standard Gaussian has finite inverse square moment. -/
theorem invSquare_standard : Integrable invSquare standard :=
  invSquare_continuous (show Continuous (gasMax 1) by unfold gasMax; fun_prop)
    (inferInstance : IsFiniteMeasure standard)

/-- The cut and normalized launch law on standard draws. -/
theorem invSquare_launch (ht : θ ∈ Icc (15:ℝ) 15.01) :
    Integrable invSquare (law ht) := by
  let d := window_filter.cut ht
  refine invSquare_density invSquare_standard (d.mc.div_const d.mass) (C := 1 / d.mass)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (d.range x).1 d.positive.le)]
  exact div_le_div_of_nonneg_right (d.range x).2 d.positive.le

/-- A surviving population after the true scaling into physical momentum. -/
theorem invSquare_survivor {u : ℝ → Space → ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01)
    (m : ℝ) (me : Measurable (u t)) (b : ∀ z, u t z ∈ Icc 0.42 1) :
    Integrable invSquare (survivorLaw ht m u t) := by
  have ig : Integrable invSquare (survivors ht (u t)) := by
    refine invSquare_density (invSquare_launch ht) (me.div_const 2) (C := 1)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [(b x).1, (b x).2]
  rw [survivorLaw,integrable_map_measure invSquare_measurable.aestronglyMeasurable
    (fuelMomentum_measurable _ _).aemeasurable]
  let r := ‖restEnergy m‖ * (‖(299792458:ℝ)⁻¹‖ * ‖(√(m / θ))⁻¹‖)
  have e : invSquare ∘ fuelMomentum m θ = fun p => 1 / r^2 * invSquare p := by
    ext p
    simp only [Function.comp_apply, invSquare, fuelMomentum, scaled, norm_smul, r,
      ← mul_assoc, mul_pow, one_div, mul_inv]
  rw [e]
  exact ig.const_mul _

/-- For the product population, the physical kinetic energy gap implies
a momentum gap, even without a density for the production measure. -/
theorem invSquare_gap [IsFiniteMeasure ρ] (hm : 0 < m)
    (gap : ∀ᵐ p ∂ρ, 1 ≤ shellK m p) :
    Integrable invSquare ρ := by
  refine Integrable.of_bound invSquare_measurable.aestronglyMeasurable 1 ?_
  filter_upwards [gap] with p hp
  apply invSquare_le
  refine hp.trans ?_
  rw [shellK, sub_le_iff_le_add, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [mul_nonneg hm.le (norm_nonneg p)]⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
