/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.FermionWallPressure
public import PlasmaLean.Design.BurnEquilibriumDistance
import all PlasmaLean.Design.FermionWallPressure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Wall pressure, incident kinetic power and field response on the shaped vessel

The electron number test and neutral-mixture inertia budget give affine power
inequalities valid under surface averaging. The separate static virial test
uses physical volume divided by the total pressure weight and a probability
measure on the wall. Their underlying Hilbert spaces may differ.
-/

public section
noncomputable section
namespace PlasmaLean.Design.WallPressureFieldBudget

open MeasureTheory FermionWallPressure
open scoped RealInnerProductSpace Matrix

/-- Outward-rounded inertia envelope in SI for an electron trial momentum
`mₑ * v`. The two displayed hypotheses are the density and mass duals
derived from electron occupation and neutrality at this wall point. -/
def inertiaTrial (v p : ℝ) : ℝ :=
  5.011e-27 * (3 * 1.000001 * p / (9.109e-31 * v ^ 2) +
    (8 * (22 / 7) / 15) * spinCap * (9.11e-31 * v) ^ 3) + 3 * p / 299792458 ^ 2

theorem inertia_envelope {p n M v m γ : ℝ} (hp : 0 ≤ p) (hv : 0 < v)
    (hm : 9.109e-31 ≤ m) (hm' : m ≤ 9.11e-31) (hγ : γ ≤ 1.000001)
    (radial : n ≤ 3 * γ * p / (m * v ^ 2) + (8 * Real.pi / 15) * spinCap * (m * v) ^ 3)
    (neutral : M ≤ 5.011e-27 * n + 3 * p / 299792458 ^ 2) : M ≤ inertiaTrial v p := by
  have hmpos : 0 ≤ m := by linarith
  have hspin : 0 ≤ spinCap := by norm_num [spinCap]
  have hπ : Real.pi ≤ 22 / 7 := by linarith only [Real.pi_lt_d6]
  unfold inertiaTrial
  apply neutral.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply radial.trans
  apply add_le_add
  · calc
      _ ≤ 3 * 1.000001 * p / (m * v ^ 2) := by gcongr
      _ ≤ _ := by gcongr
  · gcongr

/-- The earlier broad electron trial and two targeted trials, valid for all
nonnegative pressures, with outward-rounded affine coefficients. -/
theorem inertia_trials {p : ℝ} (hp : 0 ≤ p) :
    inertiaTrial 165000 p ≤ 0.197 + 6.07e-7 * p ∧
    inertiaTrial 21550 p ≤ 0.000436925 + 0.0000355371 * p ∧
    inertiaTrial 108950 p ≤ 0.05646074 + 0.00000139034 * p := by
  norm_num [inertiaTrial, spinCap, div_eq_mul_inv]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- One power test at every wall point gives the same affine test under
every common probability wall measure, regardless of local hot spots. -/
theorem averaged_trial {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (p I M : X → ℝ) {a b u : ℝ} (hu : 0 ≤ u)
    (hp : Integrable p m) (hi : Integrable I m)
    (mass : ∀ᵐ x ∂m, M x ≤ a + b * p x)
    (supp : ∀ᵐ x ∂m, 3 * u * p x - u ^ 3 * M x ≤ 8 * I x) :
    (3 * u - u ^ 3 * b) * (∫ x, p x ∂m) - u ^ 3 * a ≤ 8 * ∫ x, I x ∂m := by
  have point : ∀ᵐ x ∂m, (3 * u - u ^ 3 * b) * p x - u ^ 3 * a ≤ 8 * I x := by
    filter_upwards [mass, supp] with x hx hy
    linarith only [hy, mul_le_mul_of_nonneg_left hx (pow_nonneg hu 3)]
  have h := integral_mono_ae ((hp.const_mul _).sub (integrable_const _)) (hi.const_mul _) point
  simpa [Pi.sub_def, integral_sub (hp.const_mul _) (integrable_const _), integral_const_mul] using h

/-- The single broad trial yields useful limits with either cap. -/
theorem broad_caps {p I : ℝ}
    (trial : ∀ u : ℝ, 0 ≤ u → (3 * u - u ^ 3 * 6.07e-7) * p - u ^ 3 * 0.197 ≤ 8 * I) :
    (I ≤ 600 → p < 104.503) ∧ (I ≤ 1e7 → p < 72828) := by
  exact ⟨fun h => by linarith only [h, trial 24 (by norm_num)],
    fun h => by linarith only [h, trial 540 (by norm_num)]⟩

/-- Refined caps for the natural wall measure and for an ordinary area
measurement with the proved 1.001 geometric allowance. -/
theorem targeted_caps {p I : ℝ}
    (cool : (3 * 130 - 130 ^ 3 * 0.0000355371) * p - 130 ^ 3 * 0.000436925 ≤ 8 * I)
    (hot : (3 * 657 - 657 ^ 3 * 0.00000139034) * p - 657 ^ 3 * 0.05646074 ≤ 8 * I) :
    (I ≤ 600 → p < 18.47) ∧ (I ≤ 1e7 → p < 60895) ∧
    (I ≤ 600.6 → p < 18.5) ∧ (I ≤ 1.001e7 → p < 61000) := by
  exact ⟨fun h => by linarith only [cool, h], fun h => by linarith only [hot, h],
    fun h => by linarith only [cool, h], fun h => by linarith only [hot, h]⟩

/-- Determinant of X and the wall's coordinate tangents in the local
orthonormal frame. The positive value gives the outward density. -/
theorem graph_weight (w h wθ ws : ℝ) (hh : h ≠ 0) :
    Matrix.det (!![w / (2 * h), 0, 0; wθ, w, 0; ws, 0, h] : Matrix (Fin 3) (Fin 3) ℝ) =
      w ^ 2 / 2 := by
  simp [Matrix.det_fin_three]
  field_simp

/-- The quadratic stress multiplier, evaluated on an arbitrary vector
(u,v,z) in the radial cylindrical, vertical and azimuthal orthonormal frame.
Here x and y are the horizontal and vertical transverse offsets. -/
theorem bent_multiplier {R h x : ℝ} (hR : R ≠ 0) (hh : h ≠ 0)
    (bend : R * h = R + x) (y u v z : ℝ) :
    (u ^ 2 + v ^ 2 + z ^ 2) / h -
      2 * ((u ^ 2 + v ^ 2) / (2 * h) -
        (x * u + y * v) * u / (2 * R * h ^ 2) + x * z ^ 2 / (2 * R * h ^ 2)) =
    z ^ 2 / h ^ 2 + (x * u ^ 2 + y * u * v) / (R * h ^ 2) := by
  field_simp
  linear_combination z ^ 2 * bend

/-- Integrating the pressure weight in the radial fibre gives exactly the
same density as the boundary contraction. -/
theorem radial_weight (w : ℝ) : (∫ r : ℝ in 0..w, r) = w ^ 2 / 2 := by
  rw [integral_id]
  ring

/-- Normalize the actual shaped wall before estimating the core share. -/
theorem core_weight {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (w : X → ℝ) (hint : Integrable (fun x => w x ^ 2) m)
    (radius : ∀ᵐ x ∂m, |w x| ≤ 1.00034) :
    0.359 * (∫ x, w x ^ 2 ∂m) ≤ (0.60 : ℝ) ^ 2 := by
  have h := integral_mono_ae hint (integrable_const (1.00034 ^ 2 : ℝ)) (radius.mono fun x hx =>
    by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

/-- Four mode-support/radius bounds on the actual wall give a certified
ratio between the largest and smallest area density relative to w².
All quantities in this test use the reference minor length as unit. -/
theorem area_density_ratio {w h t s : ℝ} (wlo : 0.99966 ≤ w) (whi : w ≤ 1.00034)
    (hlo : 0.9999999 ≤ h) (hhi : h ≤ 1.0000001)
    (ht : |t| ≤ 0.00136) (hs : |s| ≤ 0.01768) :
    let k := (h / w) * Real.sqrt (1 + (t / w) ^ 2 + (s / h) ^ 2)
    0.99965 ≤ k ∧ k ≤ 1.001 * 0.99965 := by
  have wp : 0 < w := by linarith
  have hh : 0 < h := by linarith
  have ht' : |t / w| ≤ 0.001361 := by
    rw [abs_div, abs_of_pos wp, div_le_iff₀ wp]
    linarith
  have hs' : |s / h| ≤ 0.017681 := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    linarith
  have t2 := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  have s2 := pow_le_pow_left₀ (abs_nonneg _) hs' 2
  simp only [sq_abs] at t2 s2
  have low : 1 ≤ Real.sqrt (1 + (t / w) ^ 2 + (s / h) ^ 2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by nlinarith [sq_nonneg (t / w), sq_nonneg (s / h)])
  have high : Real.sqrt (1 + (t / w) ^ 2 + (s / h) ^ 2) ≤ 1.000158 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith only [t2, s2]⟩
  have hr : 0.99965 ≤ h / w := (le_div_iff₀ wp).mpr (by linarith)
  have hR : h / w ≤ 1.000342 := (div_le_iff₀ wp).mpr (by linarith)
  dsimp only
  constructor
  · simpa using mul_le_mul hr low (by norm_num) (div_nonneg hh.le wp.le)
  · have hu := mul_le_mul hR high (Real.sqrt_nonneg _) (by norm_num)
    linarith

/-- A positive bounded area-density ratio transfers a gross area mean to
the pressure multiplier's probability mean. No pointwise heat cap is needed. -/
theorem area_mean {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (k I : X → ℝ) {k₀ cap : ℝ} (h₀ : 0 < k₀) (hc : 0 ≤ cap)
    (hk : Integrable k m) (hi : Integrable I m) (hprod : Integrable (fun x => k x * I x) m)
    (pos : ∀ᵐ x ∂m, 0 ≤ I x) (bounds : ∀ᵐ x ∂m, k₀ ≤ k x ∧ k x ≤ 1.001 * k₀)
    (measured : (∫ x, k x * I x ∂m) ≤ cap * (∫ x, k x ∂m)) :
    (∫ x, I x ∂m) ≤ 1.001 * cap := by
  have h := integral_mono_ae (hi.const_mul k₀) hprod (by
    filter_upwards [pos, bounds] with x hx hy using mul_le_mul_of_nonneg_right hy.1 hx)
  have h' := integral_mono_ae hk (integrable_const (1.001 * k₀)) (bounds.mono fun _ hx => hx.2)
  simp only [integral_const, probReal_univ, one_smul] at h'
  rw [integral_const_mul] at h
  apply (mul_le_mul_iff_right₀ h₀).mp
  linarith only [h, measured, mul_le_mul_of_nonneg_left h' hc]

/-- Exact equilibrium balance on two different Hilbert spaces bounds the
signed change of wall RMS strength from below, using only interior RMS error. -/
theorem wall_strength_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E) (H B : E) {wallB wallH μ gap : ℝ}
    (balance : 2 * μ * gap = wallB ^ 2 - wallH ^ 2 - (⟪B, Q B⟫ - ⟪H, Q H⟫)) :
    2 * μ * gap ≤ wallB ^ 2 - wallH ^ 2 +
      ‖Q‖ * (2 * ‖H‖ * ‖B - H‖ + ‖B - H‖ ^ 2) := by
  have h := BurnEquilibriumDistance.magnetic_stress_price Q H (B - H)
  rw [add_sub_cancel] at h
  linarith only [balance, (abs_le.mp h).1]

/-- Apply an upper bound on the wall strength increase and a separate
interior-vector error bound. A change in wall direction alone gives no credit. -/
theorem capped_strength_budget {wallB wallH a d gap μ : ℝ}
    (hb : 0 ≤ wallB) (guide : wallH ≤ 5.01) (ha : 0 ≤ a)
    (wall : wallB ≤ wallH + a)
    (budget : 2 * μ * gap ≤ wallB ^ 2 - wallH ^ 2 + 1.000001 * (2 * 5.01 * d + d ^ 2)) :
    2 * μ * gap ≤ (2 * 5.01 * a + a ^ 2) + 1.000001 * (2 * 5.01 * d + d ^ 2) := by
  have h := pow_le_pow_left₀ hb wall 2
  linarith only [h, budget, mul_le_mul_of_nonneg_right guide ha]

/-- Numerical contradiction from any budget that cannot cover the observed
core-wall gap, with independent limits on actual wall and bulk response. -/
theorem response_test {μ p wall a d A D : ℝ} (hm : 1.25e-6 ≤ μ)
    (hw : 0 ≤ a) (hi : 0 ≤ d) (hp : 0 ≤ 154011 - p) (hwall : wall ≤ p)
    (balance : 2 * μ * (154011 - wall) ≤
      (2 * 5.01 * a + a ^ 2) + 1.000001 * (2 * 5.01 * d + d ^ 2))
    (failed : (2 * 5.01 * A + A ^ 2) + 1.000001 * (2 * 5.01 * D + D ^ 2) <
      2 * 1.25e-6 * (154011 - p)) : A < a ∨ D < d := by
  by_contra! h
  have Ha := pow_le_pow_left₀ hw h.1 2
  have Hd := pow_le_pow_left₀ hi h.2 2
  have hμ : 0 ≤ μ := by linarith
  have hk := mul_le_mul hm (sub_le_sub_left hwall 154011) hp hμ
  linarith only [hk, balance, failed, h.1, h.2, Ha, Hd]

/-- SI response thresholds. The first alternative in each result can be the
increase in wall RMS strength, while the second is the bulk vector error. -/
theorem response_prices {μ wall a d : ℝ} (hm : 1.25e-6 ≤ μ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (budget : 2 * μ * (154011 - wall) ≤
      (2 * 5.01 * a + a ^ 2) + 1.000001 * (2 * 5.01 * d + d ^ 2)) :
    (wall ≤ 18.5 → (0.01917 < a ∨ 0.01917 < d) ∧ (d ≤ 0.001 → 0.03728 < a)) ∧
    (wall ≤ 61000 → (0.01158 < a ∨ 0.01158 < d) ∧ (d ≤ 0.001 → 0.02215 < a)) := by
  constructor <;> intro h <;> constructor
  · exact response_test hm ha hd (by norm_num) h budget (by norm_num)
  · intro hsmall
    exact (response_test hm ha hd (by norm_num) h budget (D := 0.001) (by norm_num)).resolve_right
      (not_lt.mpr hsmall)
  · exact response_test hm ha hd (by norm_num) h budget (by norm_num)
  · intro hsmall
    exact (response_test hm ha hd (by norm_num) h budget (D := 0.001) (by norm_num)).resolve_right
      (not_lt.mpr hsmall)

/-- Optional calibrated cut-flux measurement. The 10 T interior cap enters
only through the transverse curvature coefficient. The lower bound on the
longitudinal term uses actual volume divided by the pressure weight. -/
theorem retained_flux_shortfall {F qB qH : ℝ} (hF : 4.999 ≤ F)
    (bulk : 0.999999 * F ^ 2 - 1e-12 * 10 ^ 2 ≤ qB)
    (guide : qH ≤ 1.000001 * 5.01 ^ 2) : qH - qB < 0.11015 := by
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4.999) hF 2
  linarith only [hs, bulk, guide]

/-- An absolute flux floor gives a wall-strength price without any small
bulk-vector perturbation assumption. -/
theorem retained_flux_wall_prices {μ p wallB wallH qB qH : ℝ} (hm : 1.25e-6 ≤ μ)
    (hb : 0 ≤ wallB) (hh : wallH ≤ 5.01) (weakTest :
      2 * μ * (154011 - p) ≤ wallB ^ 2 - wallH ^ 2 + (qH - qB))
    (cut : qH - qB < 0.11015) :
    (p ≤ 18.5 → wallH + 0.02735 < wallB) ∧ (p ≤ 61000 → wallH + 0.01219 < wallB) := by
  constructor <;> intro hp <;> by_contra! hw
  · have hs := pow_le_pow_left₀ hb hw 2
    have hg := mul_le_mul hm (sub_le_sub_left hp 154011) (by norm_num) (by linarith : 0 ≤ μ)
    linarith only [hs, hg, weakTest, hh, cut]
  · have hs := pow_le_pow_left₀ hb hw 2
    have hg := mul_le_mul hm (sub_le_sub_left hp 154011) (by norm_num) (by linarith : 0 ≤ μ)
    linarith only [hs, hg, weakTest, hh, cut]

/-- The path integral of perpendicular current density has units A/m. -/
theorem path_current {p wall J : ℝ} (core : 429000 ≤ p) (cost : p - wall ≤ 5.2 * J) :
    (wall ≤ 18.5 → 82400 < J) ∧ (wall ≤ 61000 → 70700 < J) := by
  exact ⟨fun h => by linarith, fun h => by linarith⟩

end PlasmaLean.Design.WallPressureFieldBudget
