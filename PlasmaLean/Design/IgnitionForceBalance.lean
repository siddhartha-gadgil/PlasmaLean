/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.IsobaricCoreBurn
public import PlasmaLean.Theory.Fields.WeakQuasisymmetry
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic

/-!
# The ignition tangent of a static force balance

The magnetic tangent uses the actual spatial curl, with the differentiated
Faraday law as a mixed-regularity input. The scalar path estimate only uses
right derivatives. The SI estimates concern the specified initial spectra,
conditionally isotropic emission, and the stated source and collision model.
-/

public section
namespace PlasmaLean.Design.IgnitionForceBalance

open Fields Filter MeasureTheory Set
open scoped Topology

/-- At a curl-free launch, the magnetic force derivative depends only on the
second spatial curl of the launch electric field. -/
theorem faraday_force_tangent {B : ℝ → Space → Space} {E : Space → Space} {x : Space} (μ : ℝ)
    (vac : curl (fderiv ℝ (B 0) x) = 0)
    (faraday : HasDerivWithinAt (fun t => B t x) (-curl (fderiv ℝ E x)) (Ici 0) 0)
    (spatial : HasDerivWithinAt (fun t => fderiv ℝ (B t) x)
      (-fderiv ℝ (fun y => curl (fderiv ℝ E y)) x) (Ici 0) 0) :
    HasDerivWithinAt (fun t => μ⁻¹ • cross (curl (fderiv ℝ (B t) x)) (B t x))
      (μ⁻¹ • cross (-curl (fderiv ℝ (fun y => curl (fderiv ℝ E y)) x)) (B 0 x)) (Ici 0) 0 := by
  have hc : HasDerivWithinAt (fun t => curl (fderiv ℝ (B t) x))
      (-curl (fderiv ℝ (fun y => curl (fderiv ℝ E y)) x)) (Ici 0) 0 := by
    simpa [Function.comp_def, curl] using curlCLM.hasFDerivAt.comp_hasDerivWithinAt 0 spatial
  have h := crossBilinear.hasDerivWithinAt_of_bilinear hc faraday
  let S : Space →L[ℝ] Space := μ⁻¹ • ContinuousLinearMap.id ℝ Space
  simpa [S, Function.comp_def, vac, ← crossBilinear_apply] using
    S.hasFDerivAt.comp_hasDerivWithinAt 0 h

/-- Every possible electric drive gives a magnetic force tangent perpendicular
to the vacuum guide. -/
theorem no_drive_at_parallel_source {H g : Space} (h : inner ℝ H g ≠ 0) (μ : ℝ) :
    ¬ ∃ C : Space, g = μ⁻¹ • cross (-C) H := by
  rintro ⟨C, rfl⟩
  exact h (by simp [inner_smul_right, inner_cross_right_self])

/-- Radial pressure-source variation and transversality somewhere on each
round level give a point at which every proposed magnetic tangent fails. -/
theorem radial_source_excludes_every_drive {X : Type*} (d : X → ℝ) (H er : X → Space)
    (S : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hs : S a ≠ S b)
    (hc : ContinuousOn S (Icc a b)) (hd : DifferentiableOn ℝ S (Ioo a b))
    (transverse : ∀ r ∈ Ioo a b, ∃ x, d x = r ∧ inner ℝ (H x) (er x) ≠ 0) (μ : ℝ) :
    ∃ x, d x ∈ Ioo a b ∧ ¬ ∃ C : Space, deriv S (d x) • er x = μ⁻¹ • cross (-C) (H x) := by
  obtain ⟨r, hr, hv⟩ := exists_deriv_eq_slope S hab hc hd
  obtain ⟨x, hx, hdot⟩ := transverse r hr
  refine ⟨x, hx ▸ hr, no_drive_at_parallel_source ?_ μ⟩
  rw [inner_smul_right, hx, hv]
  exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hs.symm) (sub_ne_zero.mpr hab.ne')) hdot

/-- At an initially uniform pressure, the first derivative of field-line
tangency is independent of the time derivative of the magnetic field. -/
theorem guide_tangency_tangent {B g : ℝ → Space} {dB dg : Space}
    (hB : HasDerivWithinAt B dB (Ici 0) 0) (hg : HasDerivWithinAt g dg (Ici 0) 0)
    (start : g 0 = 0) :
    HasDerivWithinAt (fun t => inner ℝ (B t) (g t)) (inner ℝ (B 0) dg) (Ici 0) 0 := by
  simpa [start] using hB.inner ℝ hg

/-- A launch derivative gives a strict linear gap for every sufficiently small
positive time, with no modulus of differentiability assumed. -/
theorem positive_linear_gap {F : ℝ → ℝ} {rate margin : ℝ} (start : F 0 = 0)
    (hF : HasDerivWithinAt F rate (Ici 0) 0) (h : margin < rate) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), margin * t < F t := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (not_lt.mpr le_rfl)).mp hF.Ioi_of_Ici
  filter_upwards [ht (Ioi_mem_nhds h), self_mem_nhdsWithin] with t hs hp
  have htpos : 0 < t := hp
  change margin < slope F 0 t at hs
  rw [slope_def_field, start, sub_zero, sub_zero] at hs
  exact (lt_div_iff₀ htpos).mp hs

/-- Signed work along a fixed path, subtracted from the pressure jump.
The work rate may be supplied by the differentiated magnetic force integral. -/
theorem path_gap {hot cold magnetic : ℝ → ℝ} {a b k margin : ℝ}
    (hhot : HasDerivWithinAt hot a (Ici 0) 0) (hcold : HasDerivWithinAt cold b (Ici 0) 0)
    (hmag : HasDerivWithinAt magnetic k (Ici 0) 0) (hp : hot 0 = cold 0)
    (hm : magnetic 0 = 0) (h : margin < a - b - k) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), margin * t < hot t - cold t - magnetic t :=
  positive_linear_gap (by simp [hp, hm]) ((hhot.sub hcold).sub hmag) h

/-- An actual line integral of the magnetic tangent. The measure can be
Lebesgue measure on the curve parameter and v its parametrized velocity. -/
theorem line_drive_bound {X : Type*} [MeasurableSpace X] (m : Measure X)
    (C H v : X → Space) {cap : ℝ} (hv : Integrable (fun x => ‖v x‖) m)
    (hc : ∀ᵐ x ∂m, ‖C x‖ * ‖H x‖ ≤ cap) :
    |∫ x, inner ℝ (cross (C x) (H x)) (v x) ∂m| ≤ cap * (∫ x, ‖v x‖ ∂m) := by
  have h := norm_integral_le_of_norm_le (hv.const_mul cap) (f := fun x =>
    inner ℝ (cross (C x) (H x)) (v x)) (hc.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_cross_le _ _).trans hx) (norm_nonneg _)))
  simpa [Real.norm_eq_abs, integral_const_mul] using h

/-- Conditional mean alpha energy, relativistic half-trace defect, and the
accepted incoming fuel cuts give the actual hot pressure-rate floor in Pa/s. -/
theorem hot_pressure_rate {b meanAlpha defect parent rate : ℝ}
    (hb : 0.005 * 1.749 ≤ b) (ha : 3420 ≤ meanAlpha) (hd : defect ≤ 6.1)
    (hp : parent ≤ 400)
    (source : rate = (2 / 3) * 5e19 * 1.602176634e-16 * b * (meanAlpha - defect - parent)) :
    140750 < rate := by
  have hq : 3013.9 ≤ meanAlpha - defect - parent := by linarith
  have h := mul_le_mul hb hq (by norm_num : (0 : ℝ) ≤ 3013.9) (by linarith)
  rw [source]
  nlinarith only [h]

/-- Summing the relativistic Jüttner energy defects at a common matched
temperature, in keV per reference pair, bounds the mixed-launch BGK debit. -/
theorem transition_defect {Nθ D : ℝ} (energy : 1.5 * Nθ ≤ 91.70)
    (thermal : (8 * 510 - 6 * 15) * D ≤ 225 * Nθ) : D < 3.45 := by
  linarith

theorem transition_pressure_rate {D rate : ℝ} (hD : D ≤ 3.45)
    (debit : -(2 / 3) * 5e19 * 1.602176634e-16 * D ≤ rate) : -18500 < rate := by
  linarith

/-- The true toroidal hot and transition volumes are exact circular-tube
volumes. This conclusion concerns the signed volume integral of the rate. -/
theorem integrated_launch_rate {hot mixed total : ℝ} (hh : 140000 ≤ hot)
    (hm : -18500 ≤ mixed) (volume : 0.70 ^ 2 * hot + (0.75 ^ 2 - 0.70 ^ 2) * mixed ≤ total) :
    67000 < total := by
  linarith

/-- A volume criterion for an arbitrarily shaped hot component. Treating the
whole complement as mixed suffices; a pure cold component incurs no debit. -/
theorem hot_fraction_suffices {f mixed total : ℝ} (hf : 37 / 317 < f)
    (hm : mixed ≤ 1 - f) (rate : 140000 * f - 18500 * mixed ≤ total) : 0 < total := by
  linarith

/-- A positive pressure-volume work tangent beyond the wall response cannot
be canceled by the nonnegative same-flux magnetic energy, even without its derivative. -/
theorem virial_gap {P W M : ℝ → ℝ} {p' w' margin : ℝ}
    (hp : HasDerivWithinAt P p' (Ici 0) 0) (hw : HasDerivWithinAt W w' (Ici 0) 0)
    (pzero : P 0 = 0) (wzero : W 0 = 0) (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ M t)
    (h : margin < 3 * p' - w') :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), margin * t < 3 * P t + M t - W t := by
  have hd : HasDerivWithinAt (fun t => 3 * P t - W t) (3 * p' - w') (Ici 0) 0 :=
    (hp.const_mul 3).sub hw
  have hl := positive_linear_gap (F := fun t => 3 * P t - W t) (by simp [pzero, wzero]) hd h
  filter_upwards [hl, hm] with t ht ht'
  linarith

/-- A unit-to-double cooling sensitivity on the hot endpoint, whenever a
right derivative of the specified radial loss law is available. -/
theorem radiating_hot_rate {hot loss : ℝ} (hh : 140750 ≤ hot) (hl : loss ≤ 9.4) :
    90500 < hot - (2 / 3) * 5e19 * 1.602176634e-16 * loss := by
  linarith

/-- On the radial launch path of length 0.05ℓ the scalar line requirement
already gives this SI bound on ℓ times the maximum second curl. -/
theorem nominal_electric_drive {μ rate ℓ Cmax : ℝ} (hμ : 0.00000125 ≤ μ)
    (hr : 140000 ≤ rate) (drive : μ * rate ≤ 5.2 * Cmax * (0.05 * ℓ)) :
    0.673 < ℓ * Cmax := by
  have h := mul_le_mul hμ hr (by norm_num : (0 : ℝ) ≤ 140000) (by linarith)
  nlinarith only [h, drive]

end PlasmaLean.Design.IgnitionForceBalance
