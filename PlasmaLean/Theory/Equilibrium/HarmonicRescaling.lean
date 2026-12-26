/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.ParallelFieldBalance
public import PlasmaLean.Theory.Fields.QSLinearSystem

/-!
# Rigidity of a scalar multiple of a vacuum magnetic field

For a divergence-free field fH in scalar-pressure balance with curl-free H,
the pressure and field-strength differentials satisfy μ dp = −f S df and
df(H) = 0, where S = |H|². Exactness of pressure forces f df to vanish
wherever dS(H) is nonzero. A single nondegenerate well of the analytic
strength rules out an open patch where dS(H) vanishes. The factor f is then
constant on the entire connected domain, even if it has zeros.
-/
public section
noncomputable section
namespace PlasmaLean.HarmonicRescaling
open Fields Set Filter
open scoped Topology RealInnerProductSpace

variable {Ω : Set Space} {p f g S : Space → ℝ} {H : Space → Space} {x z : Space} {μ : ℝ}

/-- Exactness of dp = g df gives dg ∧ df = 0 by the symmetry of both Hessians. -/
theorem wedge_zero_of_exact_multiple (hp : ContDiffAt ℝ 2 p x) (hf : ContDiffAt ℝ 2 f x)
    (hg : DifferentiableAt ℝ g x)
    (heq : fderiv ℝ p =ᶠ[𝓝 x] fun y => g y • fderiv ℝ f y) (u v : Space) :
    fderiv ℝ g x u * fderiv ℝ f x v = fderiv ℝ g x v * fderiv ℝ f x u := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdp := (hg.hasFDerivAt.smul hdf.hasFDerivAt).congr_of_eventuallyEq heq
  have hs := (hp.isSymmSndFDerivAt (by simp)).eq u v
  rw [hdp.fderiv] at hs
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] at hs
  rw [(hf.isSymmSndFDerivAt (by simp)).eq u v] at hs
  linarith

/-- The local obstruction includes the zero set of f without dividing by f. -/
theorem strength_times_rescaling_derivative (hμ : μ ≠ 0)
    (hp : ContDiffAt ℝ 2 p x) (hf : ContDiffAt ℝ 2 f x) (hS : DifferentiableAt ℝ S x)
    (heq : fderiv ℝ p =ᶠ[𝓝 x] fun y => (-(f y * S y) / μ) • fderiv ℝ f y)
    (hfield : fderiv ℝ f x (H x) = 0) (v : Space) :
    fderiv ℝ S x (H x) * (f x * fderiv ℝ f x v) = 0 := by
  let g := fun y => (-μ⁻¹) * (f y * S y)
  have hdg := (((hf.differentiableAt (by norm_num)).hasFDerivAt.mul
    hS.hasFDerivAt).const_mul (-μ⁻¹))
  have hcoef : fderiv ℝ p =ᶠ[𝓝 x] fun y => g y • fderiv ℝ f y := by
    filter_upwards [heq] with y hy
    rw [hy]
    congr 1
    dsimp [g]
    ring
  have hw := wedge_zero_of_exact_multiple hp hf hdg.differentiableAt hcoef (H x) v
  rw [hdg.fderiv] at hw
  simp only [smul_apply, add_apply, smul_eq_mul, hfield, mul_zero, add_zero] at hw
  field_simp [hμ] at hw
  linarith

/-- An actual guide trajectory with unequal endpoint strengths directly supplies
the variation witness, without a three-dimensional well or a Hessian test. -/
theorem exists_field_variation_of_trajectory {c : ℝ → Space} {T : ℝ} (hT : 0 ≤ T)
    (hS : ∀ a ∈ Ω, DifferentiableAt ℝ S a) (hin : ∀ t ∈ Icc 0 T, c t ∈ Ω)
    (hc : ∀ t ∈ Icc 0 T, HasDerivAt c (H (c t)) t)
    (hdiff : S (c T) ≠ S (c 0)) : ∃ y ∈ Ω, fderiv ℝ S y (H y) ≠ 0 := by
  by_contra! hz
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun s => S (c s)) 0 t := by
    have hcomp : HasDerivAt (fun s => S (c s)) (fderiv ℝ S (c t) (H (c t))) t :=
      (hS _ (hin t ht)).hasFDerivAt.comp_hasDerivAt t (hc t ht)
    rwa [hz (c t) (hin t ht)] at hcomp
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (fun t ht => (hd t ht).hasDerivWithinAt) (fun _ _ => le_of_eq (norm_zero : ‖(0 : ℝ)‖ = 0))
    T (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)
  exact hdiff (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound)))

/-- Analyticity of the directional derivative on the actual connected domain. -/
theorem analytic_field_strength_derivative (hS : AnalyticOnNhd ℝ S Ω)
    (hH : AnalyticOnNhd ℝ H Ω) : AnalyticOnNhd ℝ (fun y => fderiv ℝ S y (H y)) Ω := by
  intro y hy
  exact ((ContinuousLinearMap.apply ℝ ℝ :
    Space →L[ℝ] (Space →L[ℝ] ℝ) →L[ℝ] ℝ).analyticAt_bilinear _).comp
    ((hH y hy).prod (hS y hy).fderiv)

/-- A critical point with nonzero Hessian pairing against H excludes field-constant
strength on any interior open patch. A positive definite Hessian and H(z) ≠ 0
give the required pairing by taking v = H(z). -/
theorem not_locally_constant_strength_along_field
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hS : AnalyticOnNhd ℝ S Ω)
    (hH : AnalyticOnNhd ℝ H Ω) (hz : z ∈ Ω) (hcrit : fderiv ℝ S z = 0)
    (hpair : ∃ v, fderiv ℝ (fderiv ℝ S) z v (H z) ≠ 0)
    (hx : x ∈ Ω) : ¬ (∀ᶠ y in 𝓝 x, fderiv ℝ S y (H y) = 0) := by
  intro hpatch
  have ha := analytic_field_strength_derivative hS hH
  have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx hpatch
  have hnear : ∀ᶠ y in 𝓝 z, fderiv ℝ S y (H y) = 0 := by
    filter_upwards [ho.mem_nhds hz] with a ha
    exact hall ha
  obtain ⟨v, hv⟩ := hpair
  have hw := QSLinear.fderiv_apply_relation ((hS z hz).contDiffAt)
    (hH z hz).differentiableAt.hasFDerivAt (hasFDerivAt_const (0 : ℝ) z) hnear v
  exact hv (by simpa [hcrit] using hw)

/-- A Morse well supplies a point of along-field strength variation. -/
theorem exists_field_variation_of_well (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hS : AnalyticOnNhd ℝ S Ω) (hH : AnalyticOnNhd ℝ H Ω)
    (hz : z ∈ Ω) (hcrit : fderiv ℝ S z = 0)
    (hpair : ∃ v, fderiv ℝ (fderiv ℝ S) z v (H z) ≠ 0) :
    ∃ y ∈ Ω, fderiv ℝ S y (H y) ≠ 0 := by
  by_contra! hzall
  apply not_locally_constant_strength_along_field ho hc hS hH hz hcrit hpair hz
  filter_upwards [ho.mem_nhds hz] with y hy using hzall y hy

/-- If f df vanishes in a neighborhood, df vanishes at its center, including
when f itself vanishes there. Continuity of the derivative is sufficient. -/
private theorem derivative_zero_of_self_multiple
    (hf : ContDiffAt ℝ 2 f x) (v : Space)
    (hz : ∀ᶠ y in 𝓝 x, f y * fderiv ℝ f y v = 0) : fderiv ℝ f x v = 0 := by
  by_contra hne
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hval : ContinuousAt (fun y => fderiv ℝ f y v) x := hd.clm_apply continuousAt_const
  have hzero : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hz, hval.eventually_ne hne] with y hh hdy
    exact (mul_eq_zero.mp hh).resolve_right hdy
  have hder := (hzero.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (0 : ℝ) x).fderiv
  exact hne (by simp [hder])

/-- A single point where strength varies along the guide forces every
pressure-exact multiplier to be constant. Only the guide and strength are analytic. -/
theorem constant_of_strength_variation (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hμ : μ ≠ 0) (hS : AnalyticOnNhd ℝ S Ω) (hH : AnalyticOnNhd ℝ H Ω)
    (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y) (hp : ∀ y ∈ Ω, ContDiffAt ℝ 2 p y)
    (hfield : ∀ y ∈ Ω, fderiv ℝ f y (H y) = 0)
    (heq : ∀ y ∈ Ω, fderiv ℝ p y = (-(f y * S y) / μ) • fderiv ℝ f y)
    (hvar : ∃ y ∈ Ω, fderiv ℝ S y (H y) ≠ 0)
    {x₁ x₂ : Space} (h₁ : x₁ ∈ Ω) (h₂ : x₂ ∈ Ω) : f x₁ = f x₂ := by
  have hzprod (y : Space) (hy : y ∈ Ω) (v : Space) :
      f y * fderiv ℝ f y v = 0 := by
    by_contra hne
    have hd := ((hf y hy).fderiv_right (m := 1) (by norm_num)).continuousAt
    have hv : ContinuousAt (fun a => f a * fderiv ℝ f a v) y :=
      (hf y hy).continuousAt.mul (hd.clm_apply continuousAt_const)
    obtain ⟨y₀, hy₀, hnonzero⟩ := hvar
    apply hnonzero
    apply (analytic_field_strength_derivative hS hH).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hc hy _ hy₀
    filter_upwards [ho.mem_nhds hy, hv.eventually_ne hne] with a ha hnon
    have hloc := strength_times_rescaling_derivative hμ (hp a ha) (hf a ha)
      (hS a ha).differentiableAt (by filter_upwards [ho.mem_nhds ha] with b hb using heq b hb)
      (hfield a ha) v
    exact (mul_eq_zero.mp hloc).resolve_right hnon
  apply ho.is_const_of_fderiv_eq_zero hc
    (fun a ha => ((hf a ha).differentiableAt (by norm_num)).differentiableWithinAt) _ h₁ h₂
  intro a ha
  ext v
  apply derivative_zero_of_self_multiple (hf a ha) v
  filter_upwards [ho.mem_nhds ha] with b hb using hzprod b hb v

/-- Pressure-exact parallel rescaling is constant at an analytic guide admitting
a critical strength with nonzero Hessian pairing against the guide. -/
theorem constant_of_pressure_exactness (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hμ : μ ≠ 0) (hS : AnalyticOnNhd ℝ S Ω) (hH : AnalyticOnNhd ℝ H Ω)
    (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y) (hp : ∀ y ∈ Ω, ContDiffAt ℝ 2 p y)
    (hfield : ∀ y ∈ Ω, fderiv ℝ f y (H y) = 0)
    (heq : ∀ y ∈ Ω, fderiv ℝ p y = (-(f y * S y) / μ) • fderiv ℝ f y)
    (hz : z ∈ Ω) (hcrit : fderiv ℝ S z = 0)
    (hpair : ∃ v, fderiv ℝ (fderiv ℝ S) z v (H z) ≠ 0)
    {x₁ x₂ : Space} (h₁ : x₁ ∈ Ω) (h₂ : x₂ ∈ Ω) : f x₁ = f x₂ :=
  constant_of_strength_variation ho hc hμ hS hH hf hp hfield heq
    (exists_field_variation_of_well ho hc hS hH hz hcrit hpair) h₁ h₂

/-- The squared Euclidean norm of the actual analytic field is analytic. -/
theorem analytic_strength_sq (hH : AnalyticOnNhd ℝ H Ω) :
    AnalyticOnNhd ℝ (fun y => ‖H y‖ ^ 2) Ω := by
  intro y hy
  have h := ((innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).analyticAt_bilinear _).comp
    ((hH y hy).prod (hH y hy))
  change AnalyticAt ℝ (fun a => ⟪H a, H a⟫) y at h
  simpa only [real_inner_self_eq_norm_sq] using h

/-- A single point of along-field variation in the squared magnetic strength
of an analytic vacuum guide excludes nonconstant multipliers under the actual
divergence and static scalar-pressure balance equations. -/
theorem rescaled_equilibrium_constants_of_variation
    (vac : Vacuum.VacuumField Ω H) (hc : IsPreconnected Ω) (hH : AnalyticOnNhd ℝ H Ω)
    (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y)
    (div : ∀ y ∈ Ω, Vacuum.fieldDiv (fun a => f a • H a) y = 0)
    (bal : VacuumPressure.BalanceOn μ (fun a => f a • H a) p Ω)
    (hvar : ∃ y ∈ Ω, fderiv ℝ (fun a => ‖H a‖ ^ 2) y (H y) ≠ 0)
    {x₁ x₂ : Space} (h₁ : x₁ ∈ Ω) (h₂ : x₂ ∈ Ω) : f x₁ = f x₂ ∧ p x₁ = p x₂ := by
  have hdiff (a : Space) (ha : a ∈ Ω) :=
    VacuumPressure.BalanceOn.rescaled_differentials vac ha
      ((hf a ha).differentiableAt (by norm_num)) (div a ha) bal
  have hp (a : Space) (ha : a ∈ Ω) : ContDiffAt ℝ 2 p a := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    refine ⟨fun y => (-(f y * ‖H y‖ ^ 2) / μ) • fderiv ℝ f y,
      ⟨Ω, vac.isOpen.mem_nhds ha, ?_⟩, ?_⟩
    · intro y hy
      dsimp only
      rw [← (hdiff y hy).2]
      exact (bal.hasGradientAt y hy).hasFDerivAt.differentiableAt.hasFDerivAt
    · have hsc : ContDiffAt ℝ 1 (fun y => f y * ‖H y‖ ^ 2) a :=
        ((hf a ha).of_le (by norm_num)).mul ((analytic_strength_sq hH a ha).contDiffAt)
      simpa only [div_eq_mul_inv, Pi.smul_def', Nat.cast_one] using
        (hsc.neg.mul (contDiffAt_const (c := μ⁻¹))).smul
          ((hf a ha).fderiv_right (m := 1) (by norm_num))
  have hconst {a b : Space} (ha : a ∈ Ω) (hb : b ∈ Ω) : f a = f b :=
    constant_of_strength_variation vac.isOpen hc bal.permeability_pos.ne' (analytic_strength_sq hH)
      hH hf hp (fun y hy => (hdiff y hy).1) (fun y hy => (hdiff y hy).2) hvar ha hb
  refine ⟨hconst h₁ h₂, vac.isOpen.is_const_of_fderiv_eq_zero hc
    (fun a ha => ((hp a ha).differentiableAt (by norm_num)).differentiableWithinAt) ?_ h₁ h₂⟩
  intro a ha
  have hnear : f =ᶠ[𝓝 a] fun _ => f x₁ := by
    filter_upwards [vac.isOpen.mem_nhds ha] with y hy using hconst hy h₁
  have hfzero := (hnear.fderiv_eq (𝕜 := ℝ)).trans (hasFDerivAt_const (f x₁) a).fderiv
  change fderiv ℝ p a = 0
  rw [(hdiff a ha).2, hfzero, smul_zero]

/-- Actual static Maxwell balance for B = f H admits only constant multipliers
and constant pressures on a connected vacuum guide with one positive Morse
minimum. The guide need only be nonzero at the minimum. No sign or analyticity
assumption on f is used, and no wall pressure value is prescribed. -/
theorem rescaled_equilibrium_constants
    (vac : Vacuum.VacuumField Ω H) (hc : IsPreconnected Ω) (hH : AnalyticOnNhd ℝ H Ω)
    (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y)
    (div : ∀ y ∈ Ω, Vacuum.fieldDiv (fun a => f a • H a) y = 0)
    (bal : VacuumPressure.BalanceOn μ (fun a => f a • H a) p Ω)
    (hz : z ∈ Ω) (hHnz : H z ≠ 0) (hcrit : fderiv ℝ (fun a => ‖H a‖ ^ 2) z = 0)
    (hpos : ∀ v : Space, v ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (fun a => ‖H a‖ ^ 2)) z v v)
    {x₁ x₂ : Space} (h₁ : x₁ ∈ Ω) (h₂ : x₂ ∈ Ω) : f x₁ = f x₂ ∧ p x₁ = p x₂ :=
  rescaled_equilibrium_constants_of_variation vac hc hH hf div bal
    (exists_field_variation_of_well vac.isOpen hc (analytic_strength_sq hH) hH hz hcrit
      ⟨H z, (hpos (H z) hHnz).ne'⟩) h₁ h₂

end PlasmaLean.HarmonicRescaling
