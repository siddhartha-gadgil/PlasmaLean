/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelThermalMixture

/-! # Kinetic energy gaps for the relativistic pressure calibration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

/-- The two moments of a probability profile. The lower gap follows by testing
the quadratic correction against a tangent at the average pressure moment. -/
structure KineticProfile (m cap u k : ℝ) : Prop where
  below : u ≤ k
  lower : u^2 ≤ 2*(m+cap)*(k-u)
  upper : k-u ≤ cap^2/(2*m)
  ratio : k ≤ (1+cap/(2*m+cap))*u

/-- A pointwise bound on the kinetic correction on the whole support. -/
private theorem gap_pointwise {m k cap : ℝ} (hm : 0 < m) (hc : k ∈ Icc 0 cap) (a : ℝ) :
    2*a*pressureAt m k - a^2 ≤ 2*(m+cap)*(k-pressureAt m k) ∧
    k-pressureAt m k ≤ cap^2/(2*m) ∧ k ≤ (1+cap/(2*m+cap))*pressureAt m k := by
  have p := hc.1
  have q := p.trans hc.2
  have d := (deficits hm p).1
  have hv := velocity_bounds hm le_rfl hc
  have u := hv.1.trans hv.2.1
  have v := hv.2.2.1
  have g : 2*(m+k)*(k-pressureAt m k) = k^2 := by
    rw [d,mul_div_cancel₀ _ (by positivity)]
  refine ⟨?_,?_,?_⟩
  · have i := mul_le_mul_of_nonneg_right
      (by linarith only [hc.2] : 2*(m+k) ≤ 2*(m+cap)) (sub_nonneg.mpr v)
    linarith only [g,i,pow_le_pow_left₀ u v 2,sq_nonneg (pressureAt m k-a)]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [g,pow_le_pow_left₀ p hc.2 2,mul_nonneg p (sub_nonneg.mpr v)]
  · have e : k = (1+k/(2*m+k))*pressureAt m k := by
      have r : 0 < 2*m+k := by positivity
      have s : 0 < m+k := by positivity
      unfold pressureAt
      field_simp
      ring
    refine e.trans_le (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) u)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc.2 hm.le]

/-- The kinetic pressure inequalities follow from a probability population with
bounded kinetic energy. There is no supposition that the energy is constant. -/
theorem KineticProfile.of_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {m cap : ℝ} {k : X → ℝ} (hm : 0 < m) (mk : Measurable k)
    (support : ∀ᵐ x ∂μ, k x ∈ Icc 0 cap) :
    KineticProfile m cap (∫ x, pressureAt m (k x) ∂μ) (∫ x, k x ∂μ) := by
  let u := ∫ x, pressureAt m (k x) ∂μ
  have i : Integrable k μ := by
    apply (integrable_const cap).mono' mk.aestronglyMeasurable
    filter_upwards [support] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  have v := support.mono fun _ hx => velocity_bounds hm le_rfl hx
  have j : Integrable (fun x => pressureAt m (k x)) μ := by
    apply i.mono'
    · apply Measurable.aestronglyMeasurable
      unfold pressureAt
      fun_prop
    · filter_upwards [v] with x hx
      rw [Real.norm_of_nonneg (hx.1.trans hx.2.1)]
      exact hx.2.2.1
  have q := support.mono fun _ hx => gap_pointwise hm hx u
  refine ⟨integral_mono_ae j i (v.mono fun _ hx => hx.2.2.1),?_,?_,?_⟩
  · have z := integral_mono_ae ((j.const_mul (2*u)).sub (integrable_const (u^2)))
      ((i.sub j).const_mul (2*(m+cap))) (q.mono fun _ hx => hx.1)
    simp only [Pi.sub_apply,integral_sub (j.const_mul (2*u)) (integrable_const (u^2)),
      integral_const_mul,integral_sub i j,integral_const,probReal_univ,one_smul] at z
    unfold u at z
    linarith only [z]
  · have z := integral_mono_ae (i.sub j) (integrable_const (cap^2/(2*m)))
      (q.mono fun _ hx => hx.2.1)
    simpa only [Pi.sub_apply,integral_sub i j,integral_const,probReal_univ,one_smul] using z
  · have z := integral_mono_ae i (j.const_mul (1+cap/(2*m+cap))) (q.mono fun _ hx => hx.2.2)
    simpa only [integral_const_mul] using z

/-- For a nonzero pressure moment the kinetic moment is strictly larger. The
classical formula would assign too much pressure to this same kinetic energy. -/
theorem KineticProfile.strict {m cap u k : ℝ} (p : KineticProfile m cap u k)
    (hm : 0 < m) (hc : 0 ≤ cap) (hu : u ≠ 0) : u < k :=
  sub_pos.mp (pos_of_mul_pos_right ((sq_pos_of_ne_zero hu).trans_le p.lower)
    (by positivity : 0 ≤ 2*(m+cap)))

/-- Interpolating in the pressure moment changes the kinetic-energy response.
These bounds use the central electron mass, both windows and no fitted slope. -/
theorem electron_slope {low high : ℝ}
    (hl : KineticProfile (restEnergy Bosch.electron) 24 13 low)
    (hh : KineticProfile (restEnergy Bosch.electron) 55 31 high) :
    (high-low)/18 ∈ Ioo (1:ℝ) 1.09 := by
  have m := mass_bounds.1
  have n := mass_bounds.2.1
  have a : low-13 ≤ 24^2/(2*(510:ℝ)) :=
    hl.upper.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have b : 31^2 ≤ 2*(511+55)*(high-31) := hh.lower.trans
    (mul_le_mul_of_nonneg_right (by linarith only [n]) (sub_nonneg.mpr hh.below))
  have q : high ≤ (1+55/(2*(510:ℝ)+55))*31 := by
    refine hh.ratio.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by norm_num))
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  constructor <;> linarith only [a,b,q,hl.below]

/-- Uniform denominator reserves in the two kinetic-energy relaxation channels. -/
theorem PressureStock.denominators (s : PressureStock) {low high : ℝ}
    (hl : KineticProfile (restEnergy Bosch.electron) 24 13 low)
    (hh : KineticProfile (restEnergy Bosch.electron) 55 31 high) :
    3.74 < mix s.electron low high - low ∧ 0.9 < high - mix s.electron low high := by
  have p := (electron_slope hl hh).1
  have l : 3.74 < s.electron-13 := by linarith only [s.range.1]
  have u : 0.9 < 31-s.electron := by linarith only [s.range.2,s.fast_bound.1]
  have i := mul_lt_mul_of_pos_right p (by linarith only [l] : 0 < s.electron-13)
  have j := mul_lt_mul_of_pos_right p (by linarith only [u] : 0 < 31-s.electron)
  unfold mix
  constructor <;> linarith only [l,u,i,j]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
