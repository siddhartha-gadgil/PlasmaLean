/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ExteriorPressureProduction
import Mathlib.Tactic

/-! # Time-dependent magnetic stress and exterior pressure production

The Hilbert space may be the magnetic fields with the whole-vessel RMS norm.
The pressure probe becomes a bounded symmetric multiplication operator there.
The Maxwell and kinetic boundary-value reductions are in N-430.
-/

public section
noncomputable section
namespace PlasmaLean.Design.MagneticPressureProduction

open Filter
open scoped Topology

/-- The smooth core bump has mean pressure equal to the exact core pressure.
Rescale its mean-minus-volume pairing to the desired core-volume normalization. -/
theorem pressure_probe {Vc Vo h p : ℝ} (outside : Vo ≠ 0) :
    Vc / Vo * ((Vc + Vo) * h - (Vc * h + Vo * p)) = Vc * (h - p) := by
  field_simp
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Exact polarization in the full field space. The initial field may have current. -/
theorem polarize (Q : V →L[ℝ] V)
    (symm : ∀ x y, inner ℝ (Q x) y = inner ℝ (Q y) x) (a b : V) :
    inner ℝ (Q b) b - inner ℝ (Q a) a = inner ℝ (Q (b - a)) (b + a) := by
  rw [map_sub, inner_sub_left, inner_add_right, inner_add_right, symm b a]
  ring

/-- Two weak equilibrium measurements for the same probe force a change in the
actual magnetic field when the core and exterior pressure increments differ. -/
theorem field_change (Q : V →L[ℝ] V)
    (symm : ∀ x y, inner ℝ (Q x) y = inner ℝ (Q y) x)
    (a b : V) {m h₀ h₁ p₀ p₁ : ℝ} (hm : 0 ≤ m)
    (first : m * (h₀ - p₀) = -inner ℝ (Q a) a)
    (last : m * (h₁ - p₁) = -inner ℝ (Q b) b) :
    m * |(h₁ - h₀) - (p₁ - p₀)| ≤ ‖Q‖ * ‖b - a‖ * (‖b‖ + ‖a‖) := by
  have step : m * ((h₁ - h₀) - (p₁ - p₀)) = -inner ℝ (Q (b - a)) (b + a) := by
    rw [← polarize Q symm]
    linarith
  rw [← abs_of_nonneg hm, ← abs_mul, step, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (Q.le_opNorm _) (norm_add_le _ _) (norm_nonneg _) (by positivity))

/-- A fixed field allows only a common additive pressure change. -/
theorem fixed_field {m h₀ h₁ p₀ p₁ w : ℝ} (pos : 0 < m)
    (first : m * (h₀ - p₀) = w) (last : m * (h₁ - p₁) = w) :
    h₁ - h₀ = p₁ - p₀ := by
  have eq := mul_left_cancel₀ (ne_of_gt pos) (first.trans last.symm)
  linarith

omit [InnerProductSpace ℝ V] in
/-- When both fields have the same harmonic projection, this endpoint
separation forces a nonharmonic field at one of the two measurements. -/
theorem relative_field (a b H : V) :
    ‖b - a‖ ≤ 2 * max ‖a - H‖ ‖b - H‖ := by
  have tri := norm_sub_le (b - H) (a - H)
  rw [sub_sub_sub_cancel_right] at tri
  linarith [le_max_left ‖a - H‖ ‖b - H‖, le_max_right ‖a - H‖ ‖b - H‖]

/-- The projected electric drive is the minimum-norm solution of the one
measured ignition equation. The Hilbert space may itself be the admissible
subspace with its RMS inner product. -/
theorem optimal_electric_drive (G : V) (g : ℝ) (nz : G ≠ 0) :
    inner ℝ ((g / ‖G‖ ^ 2) • G) G = g ∧
    ∀ E : V, inner ℝ E G = g → ‖(g / ‖G‖ ^ 2) • G‖ ≤ ‖E‖ := by
  have pos : 0 < ‖G‖ := norm_pos_iff.mpr nz
  constructor
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  · intro E price
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos pos)]
    have work : |g| ≤ ‖E‖ * ‖G‖ := price ▸ abs_real_inner_le_norm E G
    have scale : |g| / ‖G‖ ^ 2 * ‖G‖ = |g| / ‖G‖ := by field_simp
    rw [scale]
    exact (div_le_iff₀ pos).mpr work

/-- Time-normalized work, the cross term from Faraday and the quadratic
stress are all controlled separately. The budget permits finite-energy
Maxwell launches with merely square-integrable currents in space-time. -/
theorem passive_launch_gap {rise work linear quad budget : ℝ → ℝ} {s q : ℝ}
    (core : Tendsto (fun t => rise t / t) (𝓝[>] 0) (𝓝 s))
    (exterior : Tendsto (fun t => work t / t) (𝓝[>] 0) (𝓝 0))
    (faraday : Tendsto (fun t => linear t / t) (𝓝[>] 0) (𝓝 0))
    (vanishes : Tendsto budget (𝓝[>] 0) (𝓝 0))
    (energy : ∀ᶠ t in 𝓝[>] (0 : ℝ), |quad t| ≤ t * budget t)
    (threshold : q < s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), q * t < rise t - work t - linear t - quad t := by
  have hq : Tendsto (fun t => |quad t / t|) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ vanishes
    filter_upwards [energy, self_mem_nhdsWithin] with t he ht
    have hp : 0 < t := ht
    rw [abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using he)
  have hz : Tendsto (fun t => quad t / t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hq
  have allTerms : Tendsto (fun t => (rise t - work t - linear t - quad t) / t)
      (𝓝[>] 0) (𝓝 s) := by
    simpa only [sub_div, sub_zero] using (((core.sub exterior).sub faraday).sub hz)
  filter_upwards [allTerms (Ioi_mem_nhds threshold), self_mem_nhdsWithin] with t h ht
  exact (lt_div_iff₀ (show 0 < t from ht)).mp h

/-- Area weighting in the radial test introduces an error proportional
to the two measured, nonnegative exterior pressure inventories. -/
theorem weighted_gap {h p₀ p₁ q₀ q₁ ε : ℝ}
    (first : |q₀ - p₀| ≤ ε * p₀) (last : |q₁ - p₁| ≤ ε * p₁) :
    h - (p₁ - p₀) - ε * (p₀ + p₁) ≤ h - (q₁ - q₀) := by
  linarith [(abs_le.mp first).1, (abs_le.mp last).2]

/-- Physical-unit consequences for the 0.95 and 0.6599 minor-radius cuts. -/
theorem shaped_field_floors {dWide dNarrow : ℝ}
    (wide : 2 * 0.00000125 * 0.901 * (159335 - 0.015 * 1000000) ≤ 10.4 * dWide * 10.4)
    (narrow : 2 * 0.00000125 * 0.435 * (159335 - 0.0025 * 1000000) ≤ 1.79 * dNarrow * 10.4) :
    0.0030 < dWide ∧ 0.0091 < dNarrow := by constructor <;> linarith

/-- Exact annular integral factor in units of the minor length.
The angularly dependent physical wall is enclosed by the two given radii. -/
def depthBound (a lo hi : ℝ) : ℝ :=
  (1 + 1 / 2^44) * (2 * hi ^ 3 - 3 * a * hi ^ 2 + a ^ 3) /
    (3 * (lo ^ 2 - a ^ 2))

theorem shaped_force_floors {wide narrow : ℝ}
    (wideTest : 159335 ≤ wide * depthBound 0.95 0.99966 1.00034)
    (narrowTest : 159335 ≤ narrow * depthBound 0.6599 0.99966 1.00034) :
    6180000 < wide ∧ 874000 < narrow := by
  norm_num [depthBound] at wideTest narrowTest
  constructor <;> linarith

end PlasmaLean.Design.MagneticPressureProduction
