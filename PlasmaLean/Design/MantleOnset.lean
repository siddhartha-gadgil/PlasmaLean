/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Smooth force-free onset outside a current-free shaped-wall core

An exact conservative transport equation bounds a nonresonant Fourier mode
by a radial derivative of a small product plus a small remainder. After
radial curl/div propagation and the weak wall-flux test, even a nonrepeating
mantle obeys a field-amplitude versus parallel-current tradeoff.
-/

public section
noncomputable section
namespace PlasmaLean.Design.MantleOnset

open Set

/-- The (1,1) wall trace has an order-one divisor across the cold shell.
The second input is the actual first wall cosine amplitude, whose magnitude
is greater than three. Its complex Fourier coefficient is half as large. -/
theorem driven_packet_mode {r Γ Z H : ℝ} (hr : 0.8 ≤ r) (pitch : Γ ≤ 0.1)
    (guide : 0.98 ≤ Z) (packet : H < -3) :
    Γ / r ^ 2 - Z < -0.8 ∧ 1.3 < (Z - Γ) * (-H) / 2 := by
  have hr₂ : 0.64 ≤ r ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.8) hr 2]
  have h : Γ / r ^ 2 < 0.18 := (div_lt_iff₀ (by linarith : 0 < r ^ 2)).mpr (by linarith)
  have hl := mul_le_mul (by linarith : 0.88 ≤ Z - Γ)
    (by linarith : 3 ≤ -H) (by norm_num) (by linarith : 0 ≤ Z - Γ)
  constructor <;> linarith

/-- Divide the transported conservative flux by its nonzero mode divisor.
The radial derivative of the small primitive is retained, so no bound on the
radial derivative of the current factor is charged to the estimate. -/
theorem conservative_primitive {a s : ℝ → ℂ} {a' s' u e : ℂ} {r : ℝ}
    (ha : HasDerivAt a a' r) (hs : HasDerivAt s s' r) (transport : u = -(a r * s') + e) :
    ∃ f', HasDerivAt (fun t => -(a t * s t)) f' r ∧
      u = f' + (a' * s r + e) ∧ ‖a' * s r + e‖ ≤ ‖a'‖ * ‖s r‖ + ‖e‖ := by
  have hf := (ha.mul hs).neg
  refine ⟨_, hf, ?_, ?_⟩
  · rw [transport]
    ring
  · simpa using norm_add_le (a' * s r) e

/-- Propagation of an initially zero wall mode after subtracting its
derivative forcing. Y is the measured vector mode and U its small primitive
correction. The estimate holds in the actual normed vector space. -/
theorem propagated_mode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y U dY dU : ℝ → E} {a b K err : ℝ}
    (cont : ContinuousOn (fun t => Y t - U t) (Icc a b))
    (hY : ∀ t ∈ Ico a b, HasDerivWithinAt Y (dY t) (Ici t) t)
    (hU : ∀ t ∈ Ico a b, HasDerivWithinAt U (dU t) (Ici t) t)
    (initial : Y a = U a)
    (forcing : ∀ t ∈ Ico a b, ‖dY t - dU t‖ ≤ K * ‖Y t - U t‖ + err)
    {r : ℝ} (hr : r ∈ Icc a b) : ‖Y r‖ ≤ gronwallBound 0 K err (r - a) + ‖U r‖ := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) cont
    (fun t ht => (hY t ht).sub (hU t ht)) (by simp [initial]) forcing r hr
  calc
    ‖Y r‖ = ‖(Y r - U r) + U r‖ := by simp
    _ ≤ ‖Y r - U r‖ + ‖U r‖ := norm_add_le _ _
    _ ≤ _ := by gcongr

/-- Absorb the known wall errors in the nonlinear field-current tradeoff.
Here ε is amplitude, κ is curvature, d and A are the uniform field change and
normalized parallel-current factor. The bounds on d and ε use the same
constant as the wall response and have been stated without divisions. -/
theorem onset_product {ε κ d A C K : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hκ : 0 ≤ κ) (hd₁ : d ≤ 1) (hA : A ≤ 1)
    (bend : κ ≤ K * ε ^ 2)
    (weakWall : ε ≤ C * ((d + κ) * A + κ * d + ε * d + ε ^ 2))
    (smallField : 4 * C * d ≤ 1)
    (smallWall : 4 * C * (2 * K + 1) * ε ≤ 1) : ε ≤ 2 * C * d * A := by
  have hka := mul_le_mul_of_nonneg_left hA hκ
  have hkd := mul_le_mul_of_nonneg_left hd₁ hκ
  have hh : (d + κ) * A + κ * d + ε * d + ε ^ 2 ≤
      d * A + (2 * K + 1) * ε ^ 2 + ε * d := by nlinarith only [hka, hkd, bend]
  have scaled := weakWall.trans (mul_le_mul_of_nonneg_left hh hc)
  nlinarith only [scaled, mul_le_mul_of_nonneg_right smallField he,
    mul_le_mul_of_nonneg_right smallWall he]

/-- In particular a correction of size at most M ε costs a strictly positive
parallel current in normalized units at every nonzero wall amplitude. -/
theorem linear_change_current_floor {ε C d A M : ℝ}
    (he : 0 < ε) (hc : 0 < C) (hm : 0 < M) (ha : 0 ≤ A)
    (product : ε ≤ 2 * C * d * A) (small : d ≤ M * ε) :
    1 / (2 * C * M) ≤ A := by
  have h := mul_le_mul_of_nonneg_left small (show 0 ≤ 2 * C * A by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 2 * C * M)).mpr
  apply (mul_le_mul_iff_left₀ he).mp
  nlinarith only [product, h]

/-- The two amplitudes cannot both lie below the square root of the normalized
wall drive. This is a bound on field and physical current, not on ∇current. -/
theorem sqrt_onset {ε C d A : ℝ} (hc : 0 < C) (hd : 0 ≤ d) (ha : 0 ≤ A)
    (product : ε ≤ 2 * C * d * A) : Real.sqrt (ε / (2 * C)) ≤ max d A := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨hd.trans (le_max_left d A), (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hm := mul_le_mul (le_max_left d A) (le_max_right d A) ha (hd.trans (le_max_left d A))
  nlinarith only [product, mul_le_mul_of_nonneg_left hm hc.le]

end PlasmaLean.Design.MantleOnset
