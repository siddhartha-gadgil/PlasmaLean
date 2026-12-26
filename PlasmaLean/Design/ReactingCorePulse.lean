/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Kernel.Fusion
public import PlasmaLean.Theory.Contract.PulseGain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# An angular reaction bound for evolving isotropic fuel

The microscopic kernel is the Møller relative flux times the D–T cross
section. Isotropy makes the relative-angle cosine uniform on [-1,1].
The speed spectra may change throughout the pulse. Physical cross sections,
the kinetic reduction and the complete-cycle conversion ledger are inputs.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ReactingCorePulse

open Set MeasureTheory

/-- The four angle intervals have probability 1/8 each. The remaining
half of the angular distribution only needs a nonnegative kernel. -/
theorem four_angle_lower (K : ℝ → ℝ) (hK : Continuous K) {a b c d : ℝ}
    (ha : ∀ x ∈ Icc (-1 : ℝ) (-3 / 4), a ≤ K x)
    (hb : ∀ x ∈ Icc (-3 / 4 : ℝ) (-1 / 2), b ≤ K x)
    (hc : ∀ x ∈ Icc (-1 / 2 : ℝ) (-1 / 4), c ≤ K x)
    (hd : ∀ x ∈ Icc (-1 / 4 : ℝ) 0, d ≤ K x)
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ K x) :
    (a + b + c + d) / 8 ≤ (∫ x in (-1 : ℝ)..1, K x) / 2 := by
  have segment {l r k : ℝ} (lr : l ≤ r) (floor : ∀ x ∈ Icc l r, k ≤ K x) :
      (r - l) * k ≤ ∫ x in l..r, K x := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.integral_mono_on (μ := volume) lr intervalIntegrable_const
        (hK.intervalIntegrable l r) floor)
  have join (l m r : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hK.intervalIntegrable l m) (hK.intervalIntegrable m r)
  linarith only [segment (by norm_num) ha, segment (by norm_num) hb, segment (by norm_num) hc,
    segment (by norm_num) hd, segment (by norm_num) hzero, join (-1) (-3 / 4) (-1 / 2),
    join (-1) (-1 / 2) (-1 / 4), join (-1) (-1 / 4) 0, join (-1) 0 1]

/-- Evaluated angular coefficient for the two 10 keV pressure-moment speed shells.
Speed is in m/s and one barn is 10⁻²⁸ m². -/
theorem nominal_angle_lower (K : ℝ → ℝ) (hK : Continuous K)
    (ha : ∀ x ∈ Icc (-1 : ℝ) (-3 / 4), 2.01e6 * (0.80e-28) ≤ K x)
    (hb : ∀ x ∈ Icc (-3 / 4 : ℝ) (-1 / 2), 1.86e6 * (0.50e-28) ≤ K x)
    (hc : ∀ x ∈ Icc (-1 / 2 : ℝ) (-1 / 4), 1.70e6 * (0.27e-28) ≤ K x)
    (hd : ∀ x ∈ Icc (-1 / 4 : ℝ) 0, 1.52e6 * (0.12e-28) ≤ K x)
    (hn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ K x) :
    3.97425e-23 ≤ (∫ x in (-1 : ℝ)..1, K x) / 2 := by
  convert four_angle_lower K hK ha hb hc hd hn using 1; norm_num

/-- Integrate the angular floor against the joint radial number measure of
the surviving fuels. It has mass n² when the two number densities both equal n. -/
theorem pair_rate_floor {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (angularMean : X → ℝ) {k n : ℝ} (mass : ν.real univ = n ^ 2)
    (hi : Integrable angularMean ν) (bound : ∀ᵐ x ∂ν, k ≤ angularMean x) :
    k * n ^ 2 ≤ ∫ x, angularMean x ∂ν := by
  have h := integral_mono_ae (integrable_const k) hi bound
  simpa [mass, integral_const, smul_eq_mul, mul_comm] using h

/-- If the surviving fraction starts at one and its loss rate dominates a
constant times its square, the burnt fraction is at least
`coeff * T / (1 + coeff * T)`. The coefficient is the angular rate floor
times initial number density of either species. -/
theorem depletion_lower {f : ℝ → ℝ} {T coeff : ℝ} (hT : 0 ≤ T) (hcoeff : 0 ≤ coeff)
    (hc : ContinuousOn f (Icc 0 T)) (hpos : ∀ t ∈ Icc 0 T, 0 < f t) (hinit : f 0 = 1)
    (hd : ∀ t ∈ Ioo 0 T, ∃ z, HasDerivAt f z t ∧ z ≤ -coeff * (f t) ^ 2) :
    coeff * T / (1 + coeff * T) ≤ 1 - f T := by
  have hrec {t} (ht : t ∈ interior (Icc 0 T)) :
      ∃ z, HasDerivAt (fun s => (f s)⁻¹) z t ∧ coeff ≤ z := by
    have hi : t ∈ Ioo 0 T := by simpa using ht
    have hp := hpos t ⟨hi.1.le, hi.2.le⟩
    obtain ⟨z, hz, hz'⟩ := hd t hi
    refine ⟨_, hz.inv hp.ne', ?_⟩
    apply (le_div_iff₀ (sq_pos_of_pos hp)).2
    linarith
  have continuous := hc.inv₀ fun t ht => (hpos t ht).ne'
  have diff : DifferentiableOn ℝ (fun t => (f t)⁻¹) (interior (Icc 0 T)) :=
    fun t ht => (hrec ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have derivFloor (t : ℝ) (ht : t ∈ interior (Icc 0 T)) :
      coeff ≤ deriv (fun s => (f s)⁻¹) t := by
    rw [(hrec ht).choose_spec.1.deriv]
    exact (hrec ht).choose_spec.2
  have m := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv continuous diff derivFloor
    0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  simp only [Pi.inv_apply, hinit, inv_one, sub_zero] at m
  have hp := hpos T ⟨hT, le_rfl⟩
  have h := mul_le_mul_of_nonneg_right m hp.le
  rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul] at h
  apply (div_le_iff₀ (show 0 < 1 + coeff * T by positivity)).2
  linarith only [h]

/-- More than 3% of either fuel burns in 16 s at nD=nT=5×10¹⁹ m⁻³. -/
theorem sixteen_second_burn {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 16))
    (hp : ∀ t ∈ Icc 0 16, 0 < f t) (hi : f 0 = 1)
    (hd : ∀ t ∈ Ioo 0 16, ∃ z, HasDerivAt f z t ∧ z ≤ -(3.97425e-23 * 5e19) * (f t) ^ 2) :
    0.03 < 1 - f 16 := by
  have h := depletion_lower (by norm_num : (0 : ℝ) ≤ 16)
    (by norm_num : (0 : ℝ) ≤ 3.97425e-23 * 5e19) hc hp hi hd
  norm_num at h
  linarith

/-- Stop production when precisely 3% has burned. Every earlier time retains
strictly more than 97% of both homogeneous fuel populations. -/
theorem three_percent_first_passage {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 16))
    (hp : ∀ t ∈ Icc 0 16, 0 < f t) (hi : f 0 = 1)
    (hd : ∀ t ∈ Ioo 0 16, ∃ z, HasDerivAt f z t ∧ z ≤ -(3.97425e-23 * 5e19) * (f t) ^ 2) :
    ∃ t ∈ Ioo (0 : ℝ) 16, f t = 0.97 ∧ ∀ s ∈ Ico 0 t, 0.97 < f s := by
  have burn := sixteen_second_burn hc hp hi hd
  have strict : StrictAntiOn f (Icc (0 : ℝ) 16) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 16 := by simpa using ht
    obtain ⟨z, hz, dz⟩ := hd t ht'
    rw [hz.deriv]
    exact dz.trans_lt (mul_neg_of_neg_of_pos (by norm_num)
      (sq_pos_of_pos (hp t ⟨ht'.1.le, ht'.2.le⟩)))
  obtain ⟨t, ht, equal⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 16) hc
    (show (0.97 : ℝ) ∈ Icc (f 16) (f 0) from ⟨by linarith, by rw [hi]; norm_num⟩)
  have ne0 : t ≠ 0 := by rintro rfl; linarith
  have ne16 : t ≠ 16 := by rintro rfl; linarith
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ne0.symm, lt_of_le_of_ne ht.2 ne16⟩, equal, ?_⟩
  intro s hs
  rw [← equal]
  exact strict ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2

/-- Consuming one D and one T and creating one alpha locally preserves
charge neutrality for all event counts, including in the reacting core. -/
theorem charge_balanced_birth (n y : ℝ) : (n - y) + (n - y) + 2 * y - 2 * n = 0 := by ring

/-- Positive whole-cycle electricity from neutron energy alone, assuming
the stated lower collection/conversion and upper complete-cycle costs.
N counts loaded pairs over the full charged startup volume. -/
theorem net_energy_lower {N events gross draw : ℝ} (hN : 0 < N)
    (hburn : 0.95 * 0.03 * N ≤ events)
    (hcollection : 0.40 * 0.95 * (12000 * Fusion.keV) * events ≤ gross)
    (hdraw : draw ≤ (61 / 0.50 + 5) * Fusion.keV * N) :
    (2 * Fusion.keV) * N < gross - draw := by
  have hj : 0 < Fusion.keV := by norm_num [Fusion.keV]
  linarith only [hcollection, hdraw, mul_pos hj hN,
    mul_le_mul_of_nonneg_left hburn (show 0 ≤ 0.40 * 0.95 * (12000 * Fusion.keV) by positivity)]

/-- For positive loaded volume the costed cycle meets a predeclared target
of 16 kJ per cubic metre when its independent maintenance predicate holds. -/
theorem sixteen_kJ_per_m3_goal {V events gross draw fusion start sustain : ℝ}
    {maintained : Prop} (hm : maintained) (hV : 0 < V)
    (hburn : 0.95 * 0.03 * (5e19 * V) ≤ events)
    (hcollection : 0.40 * 0.95 * (12000 * Fusion.keV) * events ≤ gross)
    (hdraw : draw ≤ (61 / 0.50 + 5) * Fusion.keV * (5e19 * V)) :
    (Contract.PulseGoal.netElectric (16000 * V) (by positivity)).Met maintained fusion start
      sustain (gross - draw) := by
  refine ⟨hm, ?_⟩
  have h := net_energy_lower (by positivity : 0 < 5e19 * V) hburn hcollection hdraw
  norm_num [Fusion.keV] at h
  linarith

end PlasmaLean.Design.ReactingCorePulse
