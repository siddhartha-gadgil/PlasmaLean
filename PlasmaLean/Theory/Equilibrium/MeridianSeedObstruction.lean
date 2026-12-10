/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.WallFluxPressure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Magnetic circulation on a meridian

The arclength and disk calculations use the actual integrals of the fields.
The geometric interpretations of the input derivatives, orientation and
rotation number are given in N-254.
-/

public section
open MeasureTheory
namespace PlasmaLean.Equilibrium.MeridianSeedObstruction

/-- Arclength Cauchy–Schwarz with s the positive poloidal speed and w = Bφ/R. -/
theorem meridian_cauchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s w : X → ℝ} (hs : ∀ x, 0 < s x) (hw : ∀ x, 0 ≤ w x)
    (hS : Integrable s μ) (hW : Integrable (fun x => Real.sqrt (w x)) μ)
    (hT : Integrable (fun x => w x / s x) μ) :
    (∫ x, Real.sqrt (w x) ∂μ)^2 ≤ (∫ x, s x ∂μ) * ∫ x, w x / s x ∂μ := by
  let v := fun x => Real.sqrt (w x) / s x
  have hv (x : X) : s x * v x = Real.sqrt (w x) := by
    dsimp [v]
    field_simp [(hs x).ne']
  have he (x : X) : s x * (v x)^2 = w x / s x := by
    dsimp [v]
    rw [div_pow, Real.sq_sqrt (hw x)]
    field_simp [(hs x).ne']
  have h := PlasmaLean.WallFluxPressure.weighted_moment_sq_le μ
    (w := s) (v := v) (e := fun x => (v x)^2)
    (Filter.Eventually.of_forall fun x => (hs x).le)
    (Filter.Eventually.of_forall fun _ => le_rfl) hS
    (by simpa only [hv] using hW) (by simpa only [he] using hT)
  simpa only [hv, he] using h

/-- Ampère and winding convert the arclength estimate to a current floor.
All speeds and the rotation number in this statement are magnitudes. -/
theorem current_floor {moment circulation advance mu current rotation : ℝ}
    (hmu : 0 < mu) (ha : 0 < advance)
    (hc : moment ^ 2 ≤ circulation * advance)
    (hamp : circulation = mu * current)
    (hrot : rotation * advance = 2 * Real.pi) :
    rotation * moment ^ 2 / (2 * Real.pi * mu) ≤ current := by
  have hr : rotation = (2 * Real.pi) / advance := (eq_div_iff ha.ne').2 hrot
  rw [hr, div_le_iff₀ (by positivity)]
  rw [hamp] at hc
  calc
    2 * Real.pi / advance * moment ^ 2 ≤ 2 * Real.pi / advance * (mu * current * advance) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = current * (2 * Real.pi * mu) := by field_simp

/-- Stokes in a radius-angle parametrization with the positively oriented
outer edge. The inner circle collapses and the radial component is periodic.
F and G are the radial derivative of the angular component and the angular
derivative of the radial component, respectively. -/
theorem polar_stokes {r T : ℝ} {aθ ar F G : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    (hf : ∀ ρ ∈ Set.uIcc 0 r, ∀ θ, HasDerivAt (fun z => aθ z θ) (F ρ θ) ρ)
    (hg : ∀ ρ, ∀ θ ∈ Set.uIcc 0 T, HasDerivAt (ar ρ) (G ρ θ) θ)
    (haxis : ∀ θ, aθ 0 θ = 0) (hper : ∀ ρ, ar ρ T = ar ρ 0) :
    (∫ ρ in (0 : ℝ)..r, ∫ θ in (0 : ℝ)..T, F ρ θ - G ρ θ) =
      ∫ θ in (0 : ℝ)..T, aθ r θ := by
  have fθ (ρ : ℝ) : Continuous (F ρ) := hF.comp (continuous_const.prodMk continuous_id)
  have gθ (ρ : ℝ) : Continuous (G ρ) := hG.comp (continuous_const.prodMk continuous_id)
  have fρ (θ : ℝ) : Continuous (fun ρ => F ρ θ) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hg0 (ρ : ℝ) : (∫ θ in (0 : ℝ)..T, G ρ θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hg ρ) ((gθ ρ).intervalIntegrable _ _),
      hper, sub_self]
  have hρ (θ : ℝ) : (∫ ρ in (0 : ℝ)..r, F ρ θ) = aθ r θ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ h => hf ρ h θ)
      ((fρ θ).intervalIntegrable _ _), haxis, sub_zero]
  have hstrip (ρ : ℝ) : (∫ θ in (0 : ℝ)..T, F ρ θ - G ρ θ) =
      ∫ θ in (0 : ℝ)..T, F ρ θ := by
    rw [intervalIntegral.integral_sub ((fθ ρ).intervalIntegrable _ _)
      ((gθ ρ).intervalIntegrable _ _), hg0, sub_zero]
  simp only [hstrip]
  have hI : IntegrableOn (Function.uncurry F) (Set.uIoc 0 r ×ˢ Set.uIoc 0 T) := by
    exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hI]
  simp only [hρ]

/-- Positive oriented curl throughout any positive-area transverse disk
forces positive meridional circulation. Normalization uses physical area or
coordinate area with its oriented Jacobian absorbed into the density. -/
theorem positive_disk_period {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {curlDensity : X → ℝ} {δ Γ : ℝ}
    (hδ : 0 < δ) (hA : 0 < μ.real Set.univ)
    (hp : ∀ᵐ x ∂μ, δ ≤ curlDensity x) (hint : Integrable curlDensity μ)
    (hstokes : Γ = ∫ x, curlDensity x ∂μ) :
    δ * μ.real Set.univ ≤ Γ ∧ 0 < Γ := by
  have h := integral_mono_ae (integrable_const δ) hint hp
  rw [integral_const, smul_eq_mul, mul_comm, ← hstokes] at h
  exact ⟨h, (mul_pos hδ hA).trans_le h⟩

/-- The meridional-disk density in Landreman's sheared family is negative
on its positive-x section, with the disk orientation dx ∧ dz. -/
theorem sheared_section_sign {q ξ x ε rate k : ℝ} (hq : 0 < Real.cos q)
    (hξ : 0 < Real.cos ξ) (hε : 0 < ε) (hr : 0 < rate) (hk : 0 < k) :
    -Real.cos q * Real.cos ξ * ((2 * x^2 + ε) / (rate * k) + rate / (2 * k)) < 0 := by
  have h : 0 < Real.cos q * Real.cos ξ * ((2 * x^2 + ε) / (rate * k) + rate / (2 * k)) :=
    by positivity
  linarith

end PlasmaLean.Equilibrium.MeridianSeedObstruction
