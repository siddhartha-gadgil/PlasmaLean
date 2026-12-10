/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CoupledCollisionalBurn
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Positive canonical layers and the reactive hoop-stress budget

The fourth normal momentum moment generates the tangential pressure
deviator in a planar full-orbit canonical distribution. The independent
annular weak test uses two actual protected traces on the bent device.
-/

public section
noncomputable section
namespace PlasmaLean.Design.GyrotropicPressureSupport
open Filter MeasureTheory
open scoped Topology

/-- Microscopic fluxes and Lorentz force on the two cubic/quadratic weak
tests for any stationary planar Vlasov density, even when separate trapped
orbit components have independent populations. The inputs a,b are A'_y,A'_z. -/
theorem vlasov_moment_tests {q : ℝ} (hq : q ≠ 0) (C x y z a b : ℝ) :
    let Fx := q * C * (y * a + z * b)
    let Fy := -q * C * x * a
    let Fz := -q * C * x * b
    C * x * (x ^ 3 / (3 * q ^ 2)) = C * x ^ 4 / (3 * q ^ 2) ∧
      Fx * (x ^ 2 / q ^ 2) = C * y * x ^ 2 / q * a + C * z * x ^ 2 / q * b ∧
      (Fx * y + Fy * x) / q = C * (y ^ 2 - x ^ 2) * a + C * y * z * b ∧
      (Fx * z + Fz * x) / q = C * y * z * a + C * (z ^ 2 - x ^ 2) * b := by
  dsimp only
  constructor
  · ring
  · constructor
    · field_simp
    · constructor <;> field_simp <;> ring

/-- The skew momentum-plane generator applied to the test for the mixed
pressure entry. Rotation leaves the relativistic energy factor unchanged. -/
theorem rotation_test {px pi : ℝ → ℝ} {x i j δ : ℝ}
    (hx : px 0 = x) (hi : pi 0 = i) (dx : HasDerivAt px (-j) 0)
    (di : HasDerivAt pi (δ * x) 0) :
    HasDerivAt (fun t => pi t * px t) (δ * x ^ 2 - i * j) 0 ∧
    HasDerivAt (fun t => px t ^ 3) (-3 * x ^ 2 * j) 0 := by
  constructor
  · convert di.mul dx using 1
    rw [hx, hi]
    ring
  · convert dx.pow 3 using 1
    rw [hx]
    ring

/-- Integration by parts on an actual momentum rotation orbit. Boundary
slices cancel after one turn, including for an arbitrary nonradial profile. -/
theorem rotation_integral {a b : ℝ} {W F dW dF : ℝ → ℝ}
    (hw : ∀ x ∈ Set.uIcc a b, HasDerivAt W (dW x) x)
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt F (dF x) x)
    (iw : IntervalIntegrable dW volume a b) (if' : IntervalIntegrable dF volume a b)
    (closed : W b * F b = W a * F a) :
    (∫ x in a..b, W x * dF x) = -(∫ x in a..b, dW x * F x) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hf iw if', closed]
  ring

/-- A zero transported Hessian makes each component of the gradient
constant on the potential curve. -/
theorem constant_component {g : ℝ → ℝ} (h : ∀ x, HasDerivAt g 0 x) (x : ℝ) :
    g x = g 0 := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt)
      (fun y => (h y).deriv) x 0

/-- Even an arbitrarily anisotropic gyrotropic tangential block annihilates
the tangent to the potential curve, because B is a quarter turn of A'. -/
theorem gyro_tangent {b d u v : ℝ} (perp : b * u + d * v = 0) (P : ℝ) :
    (P * b ^ 2) * u + (P * b * d) * v = 0 ∧
    (P * d * b) * u + (P * d ^ 2) * v = 0 := by
  exact ⟨by linear_combination P * b * perp, by linear_combination P * d * perp⟩

/-- In potential-curve arclength from the exterior, the gradient bound
integrates to a triangular stress budget for the endpoint moment error. -/
theorem agyro_budget {g : ℝ → ℝ} {S exterior ξ : ℝ} (hS : 0 ≤ S)
    (hi : IntervalIntegrable g volume 0 S)
    (h : ∀ s ∈ Set.Icc 0 S, g s ≤ exterior + ξ * s) :
    (∫ s in 0..S, g s) ≤ exterior * S + ξ * S ^ 2 / 2 := by
  have hcont : Continuous (fun s : ℝ => exterior + ξ * s) := by fun_prop
  have h' := intervalIntegral.integral_mono_on hS hi (hcont.intervalIntegrable 0 S) h
  have hi' : IntervalIntegrable (fun s : ℝ => ξ * s) volume 0 S :=
    (show Continuous (fun s : ℝ => ξ * s) by fun_prop).intervalIntegrable 0 S
  rw [intervalIntegral.integral_add
    (intervalIntegrable_const (a := 0) (b := S) (c := exterior)) hi',
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id] at h'
  simp only [sub_zero, smul_eq_mul] at h'
  linarith only [h']

/-- Measured fourth-moment difference in Pa·T²·m². For an isotropic edge,
5.2 T cap and the indicated physical widths, these are necessary genuine
agyrotropic stress defects, in pascals. -/
theorem finite_width_agyrotropy {ξ width : ℝ} (hw : 0 ≤ width)
    (budget : 62 ≤ ξ * (5.2 * width) ^ 2 / 2) :
    (width ≤ 0.001 → 4.58e6 < ξ) ∧ (width ≤ 0.02 → 11400 < ξ) := by
  constructor <;> intro h <;> by_contra! hn
  · have h' := pow_le_pow_left₀ hw h 2
    have hh := mul_le_mul hn h' (sq_nonneg _) (by norm_num)
    linarith only [hh, budget]
  · have h' := pow_le_pow_left₀ hw h 2
    have hh := mul_le_mul hn h' (sq_nonneg _) (by norm_num)
    linarith only [hh, budget]

/-- Finite endpoint moments require the affine slope to annihilate each
asymptotic potential direction. The filter can describe either end. -/
theorem end_direction {X : Type*} {l : Filter X} [NeBot l] {ay az inv U : X → ℝ}
    {g h C v w : ℝ} (aff : ∀ x, U x = g * ay x + h * az x + C)
    (hy : Tendsto (fun x => ay x * inv x) l (𝓝 v))
    (hz : Tendsto (fun x => az x * inv x) l (𝓝 w))
    (hs : Tendsto inv l (𝓝 0)) (hu : Tendsto (fun x => U x * inv x) l (𝓝 0)) :
    g * v + h * w = 0 := by
  have ha := ((hy.const_mul g).add (hz.const_mul h)).add (hs.const_mul C)
  have eq : (fun x => U x * inv x) =
      fun x => g * (ay x * inv x) + h * (az x * inv x) + C * inv x := by
    funext x
    rw [aff]
    ring
  rw [eq] at hu
  simpa using tendsto_nhds_unique ha hu

/-- A genuinely sheared pair of tabulated end fields leaves no fourth
moment slope. The moment has the same value even for finite vacuum data. -/
theorem independent_ends {g h v w s t : ℝ} (det : v * t - w * s ≠ 0)
    (left : g * v + h * w = 0) (right : g * s + h * t = 0) : g = 0 ∧ h = 0 := by
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_right det
    linear_combination t * left - w * right
  · apply (mul_eq_zero.mp ?_).resolve_right det
    linear_combination v * right - s * left

/-- Choose two neutral ion/electron pairs with positive complementary
profiles. The kinetic mass current and the fourth-moment variation cancel,
while the scalar pressure potential has positive derivative. -/
theorem complementary_pairs {mD mT me θ : ℝ} (he : 0 < me) (hd : me < mD)
    (ht : mD < mT) (hθ : 0 < θ) :
    let θ' := θ * (mD + me) * (mT - me) / ((mD - me) * (mT + me))
    let k := (mD - me) * θ / ((mT - me) * θ')
    0 < θ' ∧ 0 < k ∧
      (mD - me) * θ - k * (mT - me) * θ' = 0 ∧
      (mD + me) * θ ^ 2 - k * (mT + me) * θ' ^ 2 = 0 ∧
      0 < 2 * (θ - k * θ') := by
  have hd' := sub_pos.mpr hd
  have ht' := sub_pos.mpr (hd.trans ht)
  have hpD : 0 < mD + me := by linarith
  have hpT : 0 < mT + me := by linarith
  dsimp only
  generalize htemp : θ * (mD + me) * (mT - me) / ((mD - me) * (mT + me)) = θ'
  have pos : 0 < θ' := htemp ▸ by positivity
  refine ⟨pos, by positivity, ?_, ?_, ?_⟩
  · field_simp
    ring
  · have h := (div_eq_iff (mul_ne_zero hd'.ne' hpT.ne')).mp htemp
    field_simp
    linear_combination θ * h
  · field_simp
    nlinarith only [mul_pos (sub_pos.mpr ht) hθ]

/-- For the hot 15 keV and the dense 0.1 keV Jüttner endpoints, discard
positive hot thermal terms and bound both cold mean kinetic energies by 1 keV.
The physical ratio is unchanged by the common charge, unit and density factors. -/
theorem endpoint_mismatch {hot cold : ℝ}
    (hh : 15 ^ 2 * (1.875e6 + 2.8e6) ≤ hot)
    (hc : cold ≤ 300 * 0.1 ^ 2 * (1.877e6 + 512 + 2.2)) : 180 * cold < hot := by
  linarith only [hh, hc]

/-- Under the density/rate similarity, the rescaled hot plateau is matched
to the 320 kPa design at launch and gains over 372 kPa by its own gate. -/
theorem scaled_gate {scale p₀ gate t : ℝ} (hscale : p₀ = scale * 480652.9902)
    (hp : 320000 ≤ p₀) (ht : scale * t ≤ 6.2) (hg : scale * 1040000 ≤ gate) :
    t < 9.32 ∧ 372000 < gate - p₀ := by
  have hl : 0.6657 ≤ scale := by linarith
  constructor
  · by_contra! hc
    have h := mul_le_mul hl hc (by norm_num : 0 ≤ (9.32 : ℝ)) (by linarith : 0 ≤ scale)
    linarith
  · linarith

/-- Curvature contributes two small terms in addition to the transverse
pitch fraction. This holds for any field direction, averaged or local. -/
theorem directional_tension {r t z cs sn e κ pitch : ℝ}
    (unit : r ^ 2 + t ^ 2 + z ^ 2 = 1) (hc : |cs| ≤ 1) (hs : |sn| ≤ 1)
    (bend : |e| ≤ κ) (hp : r ^ 2 + t ^ 2 ≤ pitch) :
    |(t ^ 2 - r ^ 2) + e * (cs * (z ^ 2 - r ^ 2) + sn * r * t)| ≤ pitch + 2 * κ := by
  have htop : |t ^ 2 - r ^ 2| ≤ pitch := abs_le.mpr
    ⟨by linarith [sq_nonneg t], by linarith [sq_nonneg r]⟩
  have hd : |z ^ 2 - r ^ 2| ≤ 1 := abs_le.mpr
    ⟨by linarith [sq_nonneg t, sq_nonneg z], by linarith [sq_nonneg t, sq_nonneg r]⟩
  have hr : |r * t| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (r + t), sq_nonneg z], by nlinarith [sq_nonneg (r - t), sq_nonneg z]⟩
  have h₁ := mul_le_mul hc hd (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul hs hr (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h₁ h₂
  have mid : |cs * (z ^ 2 - r ^ 2) + sn * r * t| ≤ 2 := by
    rw [mul_assoc sn r t]
    linarith only [abs_add_le (cs * (z ^ 2 - r ^ 2)) (sn * (r * t)), h₁, h₂]
  have hκ := (abs_nonneg _).trans bend
  have hmul := mul_le_mul bend mid (abs_nonneg _) hκ
  rw [← abs_mul] at hmul
  exact (abs_add_le ..).trans (by linarith)

/-- Logarithmic shell mass is bounded by the relative buffered thickness. -/
theorem shell_log {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    (∫ r in a..b, r⁻¹) ≤ (b - a) / a := by
  rw [integral_inv_of_pos ha (ha.trans_le hb)]
  have h := Real.log_le_sub_one_of_pos (div_pos (ha.trans_le hb) ha)
  convert h using 1
  field_simp

/-- Integrate the actual change of effective tension. The measure is
normalized in the two angles and has radial density dr/r. -/
theorem gate_budget {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    (S T : X → ℝ) {rise C : ℝ} (hs : Integrable S m) (ht : Integrable T m)
    (bal : rise = ∫ x, T x - S x ∂m)
    (lo : ∀ᵐ x ∂m, -C ≤ S x) (hi : ∀ᵐ x ∂m, T x ≤ C) :
    rise ≤ 2 * C * m.real Set.univ := by
  have h := integral_mono_ae (ht.sub hs) (integrable_const (2 * C)) (by
    filter_upwards [lo, hi] with x hx hy using (show T x - S x ≤ 2 * C by linarith))
  simpa [bal, integral_const, smul_eq_mul, mul_comm] using h

/-- Energy concentration is required without any upper cap on the fields.
The angle-integrated energy here is the sum over the two snapshots. -/
theorem concentration {μ rise energy : ℝ} (hm : 1.25e-6 ≤ μ) (hr : 372000 ≤ rise)
    (budget : μ * rise ≤ (1 + 2e-12) * energy) : 0.4649 < energy := by
  have h := mul_le_mul hm hr (by norm_num) (by linarith : 0 ≤ μ)
  linarith

/-- At the physical gate, even 5.2 T everywhere at both snapshots is too
small in a 0.81-percent layer for scalar equilibrium. A unit pitch ceiling
already covers fields pointing in arbitrary directions. -/
theorem scalar_gate_exclusion {μ rise L : ℝ} (hm : 1.25e-6 ≤ μ)
    (hr : 372000 ≤ rise) (hw : L ≤ 0.0081) :
    ¬ μ * rise ≤ 2 * 5.2 ^ 2 * (1 + 2e-12) * L := by
  have h := mul_le_mul hm hr (by norm_num) (by linarith : 0 ≤ μ)
  linarith

/-- Keeping the squared transverse pitch below 0.15 makes the required
gyrotropic anisotropy exceed 131 MPa in at least one layer snapshot. -/
theorem gyro_gate_price {μ rise anis : ℝ} (hm : 1.25e-6 ≤ μ) (hr : 372000 ≤ rise)
    (budget : rise ≤ 2 * (5.2 ^ 2 / μ + anis) * (0.15 + 2e-12) * 0.0081) :
    131e6 < anis := by
  have hp : 0 < μ := by linarith
  have hmagn : (5.2 : ℝ) ^ 2 / μ ≤ 5.2 ^ 2 / 1.25e-6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
  linarith only [budget, hmagn, hr]

end PlasmaLean.Design.GyrotropicPressureSupport
