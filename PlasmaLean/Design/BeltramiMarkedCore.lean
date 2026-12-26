/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! # The inner magnetic mark under a constant Beltrami continuation

The companion note computes a mixed boundary response by a one-cell div-curl
solve. Here the curl gap, mixed finite differences, antisymmetrized radial
moments and the quantitative normal leakage are checked separately.
-/

public section
namespace PlasmaLean.Design.BeltramiMarkedCore

open Set
open scoped BigOperators

/-- A uniform flat curl estimate excludes zero-flux eigenfields after a
small Piola metric change, independently of the number of repeated cells. -/
theorem no_hidden_mode {norm curl C rate error : ℝ} (h : 0 ≤ norm) (hc : 0 ≤ C)
    (gap : norm ≤ C * curl) (equation : curl ≤ (rate + error) * norm)
    (small : C * (rate + error) < 1) : norm = 0 := by
  by_contra hn
  have pos := lt_of_le_of_ne h (Ne.symm hn)
  have bound := gap.trans (mul_le_mul_of_nonneg_left equation hc)
  nlinarith only [bound, mul_lt_mul_of_pos_right small pos]

/-- A rectangle of scalar data samples the mixed derivative without
differentiating a parameter-dependent choice of a KAM circle. -/
theorem mixed_rectangle_sample (F Fx Fxy : ℝ → ℝ → ℝ)
    (dx : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, HasDerivAt (fun t => F t y) (Fx x y) x)
    (dy : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, HasDerivAt (Fx x) (Fxy x y) y) :
    ∃ x ∈ Ioo 0 1, ∃ y ∈ Ioo 0 1,
      F 1 1 - F 1 0 - F 0 1 + F 0 0 = Fxy x y := by
  have deriv (x : ℝ) (hx : x ∈ Icc 0 1) :=
    (dx x hx 1 (by constructor <;> norm_num)).sub (dx x hx 0 (by constructor <;> norm_num))
  obtain ⟨x, hx, s⟩ := exists_hasDerivAt_eq_slope (fun x => F x 1 - F x 0)
    (fun x => Fx x 1 - Fx x 0) (by norm_num : (0 : ℝ) < 1)
    (fun z hz => (deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz => deriv z ⟨hz.1.le, hz.2.le⟩)
  have hxc : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2.le⟩
  obtain ⟨y, hy, t⟩ := exists_hasDerivAt_eq_slope (Fx x) (Fxy x) (by norm_num : (0 : ℝ) < 1)
    (fun z hz => (dy x hxc z hz).continuousAt.continuousWithinAt)
    (fun z hz => dy x hxc z ⟨hz.1.le, hz.2.le⟩)
  refine ⟨x, hx, y, hy, ?_⟩
  norm_num at s t
  linarith only [s, t]

open Finset in
/-- Antisymmetrizing two finite weighted moments gives the numerator of
the difference in Bessel logarithmic slopes. Applied to partial sums this
identity exposes nonnegative terms individually. -/
theorem radial_moment_pairs {ι : Type*} (S : Finset ι) (a b deg : ι → ℝ) :
    2 * ((∑ i ∈ S, deg i * a i) * (∑ i ∈ S, b i) -
      (∑ i ∈ S, a i) * (∑ i ∈ S, deg i * b i)) =
    ∑ i ∈ S, ∑ j ∈ S, (deg i - deg j) * (a i * b j - a j * b i) := by
  let f := fun i j => deg i * a i * b j - a i * (deg j * b j)
  have pair (i j : ι) : (deg i - deg j) * (a i * b j - a j * b i) = f i j + f j i := by
    dsimp [f]
    ring
  simp_rw [pair, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  dsimp [f]
  simp_rw [sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

/-- Eliminating the arbitrary harmonic correction at the outer radius
recovers a signed inner normal component. The common Fourier factor has
already been removed. -/
theorem corrected_inner_sample {a b A B da db slope : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : da ≠ 0) (outer : slope * da = da / 2 - A / a) :
    B / b + slope * db - db / 2 = (a * da * B - b * db * A) / (a * b * da) := by
  field_simp at outer ⊢
  linear_combination b * db * outer

/-- The multiplicative radial power and the first relative Bessel term
already force a gap between the two marked collars. -/
theorem first_mode_radial_floor {a b U' det : ℝ} (hb : 0 < b) (bmax : b ≤ 31 / 64)
    (amin : 33 / 64 ≤ a) (du : 0 < U') (dumax : U' ≤ 3 / 2)
    (firstPair : a * b * (a ^ 2 - b ^ 2) / 4 ≤ det) :
    1 / 192 ≤ det / (a * b * U') := by
  have ha : 0 < a := by linarith only [amin]
  have gap : 1 / 32 ≤ a ^ 2 - b ^ 2 := by
    nlinarith only [pow_le_pow_left₀ hb.le bmax 2,
      pow_le_pow_left₀ (by norm_num : 0 ≤ (33 : ℝ) / 64) amin 2]
  apply (le_div_iff₀ (mul_pos (mul_pos ha hb) du)).mpr
  have cost := mul_le_mul_of_nonneg_left gap (mul_nonneg ha.le hb.le)
  have cap := mul_le_mul_of_nonneg_left dumax (mul_nonneg ha.le hb.le)
  nlinarith only [firstPair, cost, cap]

/-- The supplied dyadic amplitude is the coefficient of the real sine
mode, with no complex Fourier factor of two. -/
theorem first_mode_leakage {amplitude radial : ℝ}
    (coefficient : amplitude ≤ -671743109237012 / (2 : ℝ) ^ 48)
    (response : 1 / 192 ≤ radial) : 1 / 81 < -amplitude * radial := by
  have size : (19 : ℝ) / 8 < -amplitude := by linarith only [coefficient]
  have h := mul_le_mul_of_nonneg_left response (by linarith only [size] : 0 ≤ -amplitude)
  linarith only [h, size]

/-- With the outer boundary at unit radius, both original inner marks
obey a stronger common normalized limit. -/
theorem vessel_mode_leakage {b U' det amplitude : ℝ} (hb : 0 < b) (bmax : b ≤ 17 / 32)
    (du : 0 < U') (dumax : U' ≤ 20 / 9) (pair : b * (1 - b ^ 2) / 4 ≤ det)
    (coefficient : amplitude ≤ -671743109237012 / (2 : ℝ) ^ 48) :
    19 / 100 < -amplitude * (det / (b * U')) := by
  have size : (19 : ℝ) / 8 < -amplitude := by linarith only [coefficient]
  have radial : (6615 : ℝ) / 81920 ≤ det / (b * U') := by
    apply (le_div_iff₀ (mul_pos hb du)).mpr
    have lo := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le bmax 2) hb.le
    have hi := mul_le_mul_of_nonneg_left dumax hb.le
    nlinarith only [pair, lo, hi]
  have h := mul_le_mul_of_nonneg_left radial (by linarith only [size] : 0 ≤ -amplitude)
  linarith only [h, size]

/-- An oriented normal sample at a weakly shaped, nonzero-current member
has a strict clearance from the tangency condition for either current sign. -/
theorem nonzero_trace {sample ε k : ℝ} (shaping : 0 < ε) (current : k ≠ 0)
    (bound : 1 / 100 ≤ sample / (ε * k)) : ε * |k| / 100 ≤ |sample| ∧ sample ≠ 0 := by
  have h : 0 ≤ sample / (ε * k) := by linarith only [bound]
  have pos := mul_pos shaping (abs_pos.mpr current)
  rw [← abs_of_nonneg h, abs_div, abs_mul, abs_of_pos shaping] at bound
  have floor := (le_div_iff₀ pos).mp bound
  constructor
  · linarith only [floor]
  · intro zero
    rw [zero, abs_zero] at floor
    linarith only [floor, pos]

/-- A vanishing normal on a comparison graph and the local graph-to-trace
Lipschitz bound turn the selected Fourier sample into a C¹ separation. -/
theorem marked_graph_distance {ε k sample distance : ℝ}
    (floor : ε * |k| / 100 ≤ |sample|) (normal : |sample| ≤ 4 * distance) :
    ε * |k| / 400 ≤ distance := by linarith only [floor, normal]

open scoped RealInnerProductSpace in
/-- The rigid-wall ideal energy bound uses the actual curl potential of Q.
The difference from the displacement potential pairs to zero with Q.
The inner product can be the spatial L² pairing of vector fields. -/
theorem rigid_wall_hessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A V Q : E) {rate C compression energy : ℝ} (orth : ⟪A - V, Q⟫ = 0)
    (inverse : ‖V‖ ≤ C * ‖Q‖)
    (identity : energy = ‖Q‖ ^ 2 - rate * ⟪A, Q⟫ + compression) :
    (1 - |rate| * C) * ‖Q‖ ^ 2 + compression ≤ energy := by
  rw [inner_sub_left, sub_eq_zero] at orth
  have h : |⟪A, Q⟫| ≤ C * ‖Q‖ ^ 2 := calc
    _ = |⟪V, Q⟫| := by rw [orth]
    _ ≤ ‖V‖ * ‖Q‖ := abs_real_inner_le_norm _ _
    _ ≤ C * ‖Q‖ * ‖Q‖ := mul_le_mul_of_nonneg_right inverse (norm_nonneg _)
    _ = _ := by ring
  have corr := (le_abs_self (rate * ⟪A, Q⟫)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg rate)))
  nlinarith only [identity, corr]

end PlasmaLean.Design.BeltramiMarkedCore
