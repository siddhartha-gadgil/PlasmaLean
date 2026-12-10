/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# A smooth Dirichlet pressure pedestal in a bent circular tube

The accompanying manuscript constructs the free flux surfaces by elliptic
continuation. This file checks the radial seed, flux-profile cancellation,
vacuum circular-leaf test, nonlinear field cap and compatible scale choices.
-/

public section
noncomputable section
namespace PlasmaLean.Design.DirichletPressurePedestal

/-- A positive radial source with integrated moment M has radial flux slope
M/r. Its cylindrical divergence is exactly the source S. -/
theorem radial_seed {M : ℝ → ℝ} {r S : ℝ} (hr : r ≠ 0)
    (moment : HasDerivAt M (r * S) r) :
    HasDerivAt (fun t => M t / t) (S - (M r / r) / r) r := by
  have hh := moment.div (hasDerivAt_id r) hr
  change HasDerivAt (fun t => M t / t) ((r * S * r - M r * 1) / r ^ 2) r at hh
  convert hh using 1
  field_simp [hr]

/-- Ground-state identity used to prove invertibility on the fixed disk.
Substitute a regular angular mode z=g w with g=q' solving mode one.
The left side is r times the derivative of r g² w'. -/
theorem angular_kernel_identity {r m V g dg ddg w dw ddw : ℝ}
    (seed : r ^ 2 * ddg + r * dg = (1 + r ^ 2 * V) * g)
    (modeEq : r ^ 2 * (ddg * w + 2 * dg * dw + g * ddw) +
      r * (dg * w + g * dw) = (m ^ 2 + r ^ 2 * V) * (g * w)) :
    r ^ 2 * g ^ 2 * ddw + (r * g ^ 2 + 2 * r ^ 2 * g * dg) * dw =
      (m ^ 2 - 1) * g ^ 2 * w := by
  linear_combination g * modeEq - g * w * seed

/-- The pressure and source terms in the freely prescribed squared toroidal
guide. The additive guide constant and axis calibration have zero derivative. -/
theorem squared_guide_derivative {primitive pressure : ℝ → ℝ} {u S slope : ℝ}
    (hp : HasDerivAt primitive S u) (hP : HasDerivAt pressure slope u)
    (guide k μ hot : ℝ) :
    HasDerivAt (fun v => guide - 2 * k ^ 2 * primitive v + 2 * μ * (hot - pressure v))
      (-(2 * k ^ 2 * S) - 2 * μ * slope) u := by
  convert ((hp.const_mul (2 * k ^ 2)).const_sub guide).add
    ((hP.const_sub hot).const_mul (2 * μ)) using 1
  ring

/-- Pointwise equivalence of the physical Grad–Shafranov residual and the
two-parameter equation. L is Δu−κ uₓ/h, P' is a derivative in physical
flux divided by R₀ℓ; taperSlope is the derivative in the rescaled label. -/
theorem grad_shafranov_iff {k κ μ drop δ x L source taperSlope FF' P' : ℝ}
    (hk : k ≠ 0) (scale : δ * k ^ 2 = μ * drop * κ)
    (pressureLaw : k * P' = drop * taperSlope)
    (guideLaw : FF' = -k * source - μ * P') :
    k * L + FF' + μ * (1 + κ * x) ^ 2 * P' = 0 ↔
      L - source + δ * (2 * x + κ * x ^ 2) * taperSlope = 0 := by
  have residual :
      k * (k * L + FF' + μ * (1 + κ * x) ^ 2 * P') =
      k ^ 2 * (L - source + δ * (2 * x + κ * x ^ 2) * taperSlope) := by
    rw [guideLaw]
    linear_combination μ * κ * (2 * x + κ * x ^ 2) * pressureLaw -
      (2 * x + κ * x ^ 2) * taperSlope * scale
  constructor
  · intro h
    exact (mul_eq_zero.mp (by simpa [h] using residual.symm)).resolve_left (pow_ne_zero 2 hk)
  · intro h
    exact (mul_eq_zero.mp (by simpa [h] using residual)).resolve_left hk

/-- In the cold, source-free collar a circular radial flux at positive
curvature has zero radial derivative. Compare the top and outboard points of
one circle in the equation multiplied by h. -/
theorem radial_vacuum_slope_zero {κ r lap slope : ℝ}
    (hκ : κ ≠ 0) (top : lap = 0)
    (outboard : (1 + κ * r) * lap - κ * slope = 0) : slope = 0 := by
  rw [top, mul_zero, zero_sub, neg_eq_zero] at outboard
  exact (mul_eq_zero.mp outboard).resolve_left hκ

/-- The axis calibration fixes the total strength there exactly, including
the toroidal metric factor and the primitive evaluated at the displaced axis. -/
theorem axis_strength {axisScale k integrated guideSq B : ℝ} (hh : 0 < axisScale)
    (hB : 0 ≤ B) (cal : guideSq = 25 * axisScale ^ 2 + 2 * k ^ 2 * integrated)
    (mag : axisScale ^ 2 * B ^ 2 = guideSq - 2 * k ^ 2 * integrated) : B = 5 := by
  have h : axisScale ^ 2 * (B ^ 2 - 25) = 0 := by linear_combination mag + cal
  have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hh.ne')
  nlinarith

/-- Strict SI ceiling for a five-tesla calibrated branch. The 0.001 T² term
collects guide calibration and the small poloidal correction. -/
theorem nominal_field_cap {μ drop h B remainder : ℝ} (hμ : 0 ≤ μ)
    (muMax : μ ≤ 1.2567e-6) (dropMax : drop ≤ 480653) (hMetric : 0.99999 ≤ h)
    (hRem : remainder ≤ 0.001)
    (strength : h ^ 2 * B ^ 2 ≤ 25 + 2 * μ * drop + remainder) : B < 5.12 := by
  have hMuDrop : μ * drop ≤ (1.2567e-6 : ℝ) * 480653 :=
    (mul_le_mul_of_nonneg_left dropMax hμ).trans (by gcongr)
  by_contra! hc
  have hl := mul_le_mul
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.99999) hMetric 2)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5.12) hc 2)
    (sq_nonneg _) (sq_nonneg _)
  nlinarith only [hMuDrop, hl, strength, hRem]

/-- At fixed positive minor length, both kℓ below a positive current budget
and κ/k² below an elliptic continuation budget are compatible with any finite
lower winding-scale target k/κ. No uniform finite-aspect threshold is assumed. -/
theorem compatible_scales {ell budget continuation winding : ℝ}
    (he : 0 < ell) (hI : 0 < budget) (hd : 0 < continuation) (hw : 0 < winding) :
    ∃ k > 0, k * ell < budget ∧ ∃ κmax > 0, ∀ κ ∈ Set.Ioo 0 κmax,
      κ / k ^ 2 < continuation ∧ winding < k / κ := by
  let k := budget / ell / 2
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k, hk, ?_, min (continuation * k ^ 2) (k / winding), lt_min (by positivity)
    (div_pos hk hw), ?_⟩
  · dsimp [k]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ budget he.ne']
    linarith
  · intro κ hκ
    obtain ⟨hκd, hκw⟩ := lt_min_iff.mp hκ.2
    exact ⟨(div_lt_iff₀ (sq_pos_of_pos hk)).mpr hκd,
      (lt_div_iff₀ hκ.1).mpr (by simpa [mul_comm] using (lt_div_iff₀ hw).mp hκw)⟩

end PlasmaLean.Design.DirichletPressurePedestal
