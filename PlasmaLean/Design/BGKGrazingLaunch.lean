/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ResonantGrazingLaunch
public import PlasmaLean.Design.GrazingLaunchHolonomy
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-!
# BGK calibration at a resonant grazing launch

A symmetric boundary gain and the kinetic loss contribute an exact
normal derivative at resonance. Empty electron shells test the actual
gain with three distinct physical directions. An occupied radial shell
can also calibrate a spatially variable collision rate.
-/

public section
noncomputable section

namespace PlasmaLean.Design.BGKGrazingLaunch

open Set Filter EuclideanGeometry
open scoped Topology

/-- Exact combination of the sourced wall jets. The source terms include
the grazing azimuth derivative from commuting the grazing time equation
with angle differentiation and the quadratic pitch coefficient. -/
theorem sourced_second_jet
    {a k xa ya za c dc ell normalB h₂ dh₂ xh yh zh h₁ dh₀ : ℝ}
    {ds₁ s₂ zs₀ ns₀ : ℝ}
    (oddJet : h₁ = s₂ - dh₂ + xh / 2)
    (evenJet : dh₀ = ds₁ - 2 * xa * h₂ - 2 * a * dh₂ - dc * zh + c * yh - c * zs₀)
    (differentiated : dh₀ + a * h₁ - k * xh - ell * yh - normalB * zh = ns₀)
    (angular : c - ell = -za) (transverse : -dc - normalB = ya) :
    3 * a * dh₂ + 2 * xa * h₂ =
      (a / 2 - k) * xh - za * yh + ya * zh + ds₁ + a * s₂ - c * zs₀ - ns₀ := by
  rw [oddJet, evenJet] at differentiated
  linear_combination -differentiated + yh * angular + zh * transverse

/-- At zero normal acceleration the unknown normal derivative in the
loss cancels exactly with its angular derivative. The rate may depend on
position and time. All quantities are evaluated at a single momentum. -/
theorem resonant_bgk_loss {V R ν νn F G c zF zG nF nG : ℝ}
    (normalJet : nF = -c * zF)
    (source : V * R = -c * ν * (zG - zF) - νn * (G - F) - ν * (nG - nF)) :
    V * R = νn * F - ((νn * G + ν * nG) + c * ν * zG) := by
  rw [normalJet] at source
  linear_combination source

/-- This is the Frechet-directional log derivative of a positive
rate-weighted BGK gain at fixed physical grazing momentum. The real
variable parametrizes the outward normal line. -/
theorem matched_gain_jet (α β tilt : ℝ → ℝ) {x αn βn tn P K : ℝ}
    (hα : HasDerivAt α αn x) (hβ : HasDerivAt β βn x) (ht : HasDerivAt tilt tn x) :
    HasDerivAt (fun s => Real.exp (α s - K * β s + P * tilt s))
      (Real.exp (α x - K * β x + P * tilt x) * (αn - K * βn + P * tn)) x := by
  exact ((hα.sub (hβ.const_mul K)).add (ht.const_mul P)).exp

/-- In quarter-turn angle units a hyperbolic second form has alternating
principal values. A magnetic contribution smaller than both gaps gives
four distinct physical resonances at finite radius by the intermediate
value theorem, without first assuming regularity of any of the roots. -/
theorem four_tail_resonances {k₁ k₂ M : ℝ} (a : ℝ → ℝ) (smooth : Continuous a)
    (plus : M < k₁) (minus : M < -k₂)
    (h₀ : |a 0 - k₁| ≤ M) (h₁ : |a 1 - k₂| ≤ M) (h₂ : |a 2 - k₁| ≤ M)
    (h₃ : |a 3 - k₂| ≤ M) (h₄ : |a 4 - k₁| ≤ M) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∃ r₁ ∈ Ioo (1 : ℝ) 2, ∃ r₂ ∈ Ioo (2 : ℝ) 3,
      ∃ r₃ ∈ Ioo (3 : ℝ) 4, a r₀ = 0 ∧ a r₁ = 0 ∧ a r₂ = 0 ∧ a r₃ = 0 := by
  have p₀ : 0 < a 0 := by linarith only [(abs_le.mp h₀).1, plus]
  have n₁ : a 1 < 0 := by linarith only [(abs_le.mp h₁).2, minus]
  have p₂ : 0 < a 2 := by linarith only [(abs_le.mp h₂).1, plus]
  have n₃ : a 3 < 0 := by linarith only [(abs_le.mp h₃).2, minus]
  have p₄ : 0 < a 4 := by linarith only [(abs_le.mp h₄).1, plus]
  obtain ⟨r₀, h₀, hit₀⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1)
    smooth.continuousOn ⟨n₁, p₀⟩
  obtain ⟨r₁, h₁, hit₁⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2)
    smooth.continuousOn ⟨n₁, p₂⟩
  obtain ⟨r₂, h₂, hit₂⟩ := intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3)
    smooth.continuousOn ⟨n₃, p₂⟩
  obtain ⟨r₃, h₃, hit₃⟩ := intermediate_value_Ioo (by norm_num : (3 : ℝ) ≤ 4)
    smooth.continuousOn ⟨n₃, p₄⟩
  exact ⟨r₀, h₀, r₁, h₁, r₂, h₂, r₃, h₃, hit₀, hit₁, hit₂, hit₃⟩

/-- Three distinct resonance directions on the actual unit circle
determine any affine calibration of their tangential components. -/
theorem three_unit_resonances {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (rank : Module.finrank ℝ E = 2)
    (v : Fin 3 → E) (distinct : Function.Injective v) (unit : ∀ i, ‖v i‖ = 1)
    (A : E →ᵃ[ℝ] ℝ) (calibrated : ∀ i, A (v i) = 0) : A = 0 := by
  have sphere : Cospherical (range v) := by
    refine ⟨(0 : E), 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa using unit i
  have independent := sphere.affineIndependent (Subset.rfl) distinct
  have span := independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [rank])
  apply AffineMap.ext_on span
  rintro _ ⟨i, rfl⟩
  exact calibrated i

/-- Two distinct shell energies separate log-density and inverse
temperature gradients after direction calibration. -/
theorem two_energy_levels {αn βn K₁ K₂ : ℝ} (levels : K₁ ≠ K₂)
    (one : αn - K₁ * βn = 0) (two : αn - K₂ * βn = 0) :
    αn = 0 ∧ βn = 0 := by
  have prod : (K₁ - K₂) * βn = 0 := by linear_combination two - one
  have zero := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr levels)
  exact ⟨by simpa [zero] using one, zero⟩

/-- An occupied homogeneous radial plateau detects the rate gradient
missed by an empty shell. -/
theorem radial_rate_calibration {νn F : ℝ} (occupied : 0 < F) (calibrated : νn * F = 0) :
    νn = 0 := (mul_eq_zero.mp calibrated).resolve_right occupied.ne'

/-- A one-dimensional analytic identity in the actual direction angle
continues the calibration of a tangentially boosted gain along a physical
hyperbolic-resonance arc. No analyticity in wall position is assumed. -/
theorem angular_gain_calibration (D : ℝ → ℝ) {I : Set ℝ} (arc : IsPreconnected I)
    (analytic : AnalyticOnNhd ℝ D I) {s : ℝ} (inside : s ∈ I) (tail : D =ᶠ[𝓝 s] 0) :
    ∀ t ∈ I, D t = 0 :=
  analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero arc inside tail

/-- The observed second compatibility at a true resonance, expressed in
the four measured angular and spatial launch jets. -/
def residual (xa k za ya h₂ xh yh zh : ℝ) : ℝ :=
  2 * xa * h₂ + k * xh + za * yh - ya * zh

/-- An independently calibrated source leaves the same physical
resonance equation for the actual launch, including a nonseparable one. -/
theorem calibrated_residual {V νn F gain xa k za ya h₂ xh yh zh : ℝ}
    (speed : V ≠ 0) (jet : V * residual xa k za ya h₂ xh yh zh = νn * F - gain)
    (emission : gain = 0) (rate : νn = 0) :
    residual xa k za ya h₂ xh yh zh = 0 := by
  rw [emission, rate, zero_mul, sub_zero] at jet
  exact (mul_eq_zero.mp jet).resolve_left speed

/-- A nonzero physical resonant residual supplies an anisotropy error
floor for general perturbed launches. The two spatial derivatives use a
reference length so all four measured errors have the same units. -/
theorem perturbation_cost {xa k za ya L err h₂ xh yh zh a₂ ax ay az : ℝ}
    (length : 0 < L) (second : |h₂ - a₂| ≤ err) (vertical : |zh - az| ≤ err)
    (along : L * |xh - ax| ≤ err) (across : L * |yh - ay| ≤ err)
    (compatible : residual xa k za ya a₂ ax ay az = 0) :
    |residual xa k za ya h₂ xh yh zh| ≤
      (2 * |xa| + (|k| + |za|) / L + |ya|) * err := by
  have along' : |xh - ax| ≤ err / L := (le_div_iff₀ length).mpr (by linarith only [along])
  have across' : |yh - ay| ≤ err / L := (le_div_iff₀ length).mpr (by linarith only [across])
  have diff : residual xa k za ya h₂ xh yh zh =
      2 * xa * (h₂ - a₂) + k * (xh - ax) + za * (yh - ay) - ya * (zh - az) := by
    unfold residual at compatible ⊢
    linear_combination compatible
  rw [diff]
  calc
    _ ≤ |2 * xa * (h₂ - a₂) + k * (xh - ax) + za * (yh - ay)| + |ya * (zh - az)| :=
      abs_sub _ _
    _ ≤ (|2 * xa * (h₂ - a₂)| + |k * (xh - ax)|) + |za * (yh - ay)| + |ya * (zh - az)| := by
      linarith only [abs_add_le (2 * xa * (h₂ - a₂)) (k * (xh - ax)),
        abs_add_le (2 * xa * (h₂ - a₂) + k * (xh - ax)) (za * (yh - ay))]
    _ ≤ (2 * |xa| + (|k| + |za|) / L + |ya|) * err := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have e₁ := mul_le_mul_of_nonneg_left second (by positivity : 0 ≤ 2 * |xa|)
      have e₂ := mul_le_mul_of_nonneg_left along' (abs_nonneg k)
      have e₃ := mul_le_mul_of_nonneg_left across' (abs_nonneg za)
      have e₄ := mul_le_mul_of_nonneg_left vertical (abs_nonneg ya)
      simp only [div_eq_mul_inv] at e₂ e₃ ⊢
      linarith only [e₁, e₂, e₃, e₄]

end PlasmaLean.Design.BGKGrazingLaunch
