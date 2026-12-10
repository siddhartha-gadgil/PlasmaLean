/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.IsotropicChargeRigidity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Electric work translates a locally isotropic particle spectrum

The path parameter is spatial. The physical pulse time stays fixed. Energy and
electric work use the same units. Only positive kinetic energies along the path
are tested. An odd source or a departure from the shell law is visible in the
derivative along the translated energy. -/

public section
noncomputable section
namespace PlasmaLean.Kinetic.ElectricWorkSpectrum
open Set MeasureTheory Filter
open scoped Topology

/-- Cancel the momentum-to-kinetic-energy Jacobian in the odd streaming law. -/
theorem kinetic_energy_transport {r e q E dx dr dK : ℝ} (hr : 0 < r) (he : 0 < e)
    (shell : dx = -q * E * (e / r) * dr) (energy : dr = (r / e) * dK) :
    dx + q * E * dK = 0 := by
  rw [shell, energy]
  field_simp
  ring

/-- The derivative along a spatial path and a simultaneously shifted energy shell.
The differential of the phase density (or its log) is evaluated on the two tangents. -/
theorem shifted_derivative {F : ℝ × ℝ → ℝ} {W : ℝ → ℝ} {s K power error : ℝ}
    {D : (ℝ × ℝ) →L[ℝ] ℝ} (regular : HasFDerivAt F D (s, K + W s))
    (work : HasDerivAt W power s) (law : D (1, power) = error) :
    HasDerivAt (fun u => F (u, K + W u)) error s := by
  have curve := (hasDerivAt_id s).prodMk (work.const_add K)
  simpa [Function.comp_def, id_eq, law] using regular.comp_hasDerivAt s curve

/-- Path-integrated error in the energy-shift law, with a bound on each spatial prefix. -/
theorem translated_error {L K : ℝ} (hL : 0 ≤ L) (F : ℝ × ℝ → ℝ) (W err : ℝ → ℝ)
    (start : W 0 = 0)
    (derivative : ∀ s ∈ Icc 0 L, HasDerivAt (fun u => F (u, K + W u)) (err s) s)
    (integrable : IntervalIntegrable err volume 0 L) :
    |F (L, K + W L) - F (0, K)| ≤ ∫ s in 0..L, |err s| := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa [uIcc_of_le hL] using derivative) integrable
  simpa only [h, start, add_zero] using intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := err) hL

/-- The exact frozen-time law with zero residual gives a translation by net electric work. -/
theorem translated_spectrum {L K : ℝ} (hL : 0 ≤ L) (F : ℝ × ℝ → ℝ) (W : ℝ → ℝ)
    (start : W 0 = 0)
    (law : ∀ s ∈ Icc 0 L, HasDerivAt (fun u => F (u, K + W u)) 0 s) :
    F (L, K + W L) = F (0, K) := by
  have h := translated_error hL F W (fun _ => 0) start law (intervalIntegrable_const)
  simpa [sub_eq_zero] using h

/-- An unbounded positive core tail cannot translate to a compactly supported
edge, irrespective of the signed work or the energy threshold along the path. -/
theorem no_truncated_edge {core edge : ℝ → ℝ} {threshold cutoff W : ℝ}
    (tail : ∀ a, ∃ k ≥ a, 0 < core k) (empty : ∀ k ≥ cutoff, edge k = 0) :
    ¬ ∀ k ≥ threshold, edge (k + W) = core k := by
  intro shifted
  obtain ⟨k, hk, positive⟩ := tail (max threshold (cutoff - W))
  have hs := shifted k ((le_max_left _ _).trans hk)
  have cut : cutoff - W ≤ k := (le_max_right _ _).trans hk
  rw [empty _ (by linarith only [cut])] at hs
  exact positive.ne' hs.symm

/-- A nonzero loop work gives period equality in the high-energy tail. If the
period is positive and the tail decays, that tail must vanish on the entire ray. -/
theorem vanishing_tail_of_period {f : ℝ → ℝ} {K P : ℝ} (hP : 0 < P)
    (period : ∀ k ≥ K, f (k + P) = f k) (decay : Tendsto f atTop (𝓝 0)) :
    ∀ k ≥ K, f k = 0 := by
  intro k hk
  have shift (n : ℕ) : f (k + n * P) = f k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have lower : K ≤ k + n * P := hk.trans (le_add_of_nonneg_right (by positivity))
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, period _ lower]
      exact ih
  have growth : Tendsto (fun n : ℕ => k + n * P) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hP)
  have lim : Tendsto (fun _ : ℕ => f k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, shift] using decay.comp growth
  exact tendsto_nhds_unique tendsto_const_nhds lim

/-- Any closed-path shift preserving an unbounded positive decaying tail is zero.
This also covers negative work for the original orientation of the loop. -/
theorem closed_work_zero {f : ℝ → ℝ} {K W : ℝ} (shift : ∀ k ≥ K, f (k + W) = f k)
    (decay : Tendsto f atTop (𝓝 0)) (tail : ∀ a, ∃ k ≥ a, 0 < f k) : W = 0 := by
  obtain ⟨k, hk, hpos⟩ := tail K
  rcases lt_trichotomy W 0 with hn | hz | hp
  · have reverse : ∀ j ≥ K, f (j + -W) = f j := by
      intro j hj
      simpa only [add_assoc, neg_add_cancel, add_zero] using
        (shift (j + -W) (by linarith only [hj, hn])).symm
    exact (hpos.ne' (vanishing_tail_of_period (neg_pos.mpr hn) reverse decay k hk)).elim
  · exact hz
  · exact (hpos.ne' (vanishing_tail_of_period hp shift decay k hk)).elim

/-- On a closed path through one thermal spectrum its normalization cancels.
The allowed log residual times the thermal energy bounds absolute electric work. -/
theorem loop_work_bound {a k W θ d : ℝ} (hθ : 0 < θ)
    (fit : |(a - (k + W) / θ) - (a - k / θ)| ≤ d) : |W| ≤ θ * d := by
  have label : (a - (k + W) / θ) - (a - k / θ) = -(W / θ) := by ring
  rw [label, abs_neg, abs_div, abs_of_pos hθ] at fit
  simpa only [mul_comm] using (div_le_iff₀ hθ).mp fit

/-- Even a single common translated energy band forbids incompatible endpoint log slopes
when the measured residuals are small. Each allowance includes any endpoint fit error. -/
theorem slope_gap {a b βhot βcold k₀ k₁ W d₀ d₁ : ℝ}
    (first : |(b - βcold * (k₀ + W)) - (a - βhot * k₀)| ≤ d₀)
    (second : |(b - βcold * (k₁ + W)) - (a - βhot * k₁)| ≤ d₁) :
    |(βcold - βhot) * (k₁ - k₀)| ≤ d₀ + d₁ := by
  obtain ⟨l₀, u₀⟩ := abs_le.mp first
  obtain ⟨l₁, u₁⟩ := abs_le.mp second
  apply abs_le.mpr
  constructor <;> linarith only [l₀, u₀, l₁, u₁]

/-- For 15 keV and 0.1 keV endpoint spectra, sampled one keV apart, an unknown
electric work and arbitrary normalizations still leave a finite log discrepancy. -/
theorem hot_cold_log_price {d₀ d₁ : ℝ} (gap : |(1 / 0.1 - 1 / 15 : ℝ) * 1| ≤ d₀ + d₁) :
    149 / 30 ≤ max d₀ d₁ := by
  norm_num at gap
  linarith only [gap, le_max_left d₀ d₁, le_max_right d₀ d₁]

/-- For an energy-dependent isotropic distribution and electrostatic force, a positive
potential difference subtracts the same kinetic energy from every accessible shell. -/
theorem electrostatic_example (g : ℝ → ℝ) (K edge core : ℝ) :
    g ((K + (edge - core)) + core) = g (K + edge) := by congr 1; ring

/-- A stationary mixture with different pressure temperatures at the two endpoints.
At the edge the hot and cold populations have number ratio 1:999. The potential
energy difference here changes this to 3:1 without changing the hot tail slope.
Temperatures and the potential energy difference are in keV. -/
theorem two_temperature_example :
    let U := Real.log 2997 / (20 - 1 / 15)
    let hot := Real.exp (-U / 15)
    let cold := 999 * Real.exp (-20 * U)
    hot = 3 * cold ∧ (15 * hot + 0.05 * cold) / (hot + cold) = 11.2625 ∧
      ((15 + 0.05 * 999) / 1000 : ℝ) = 0.06495 := by
  dsimp only
  set U : ℝ := Real.log 2997 / (20 - 1 / 15)
  have split : -U / 15 = Real.log 2997 + -20 * U := by dsimp [U]; ring
  have ratio : Real.exp (-U / 15) = 3 * (999 * Real.exp (-20 * U)) := by
    rw [split, Real.exp_add, Real.exp_log (by norm_num)]
    ring
  refine ⟨ratio, ?_, by norm_num⟩
  rw [ratio]
  field_simp
  ring

end PlasmaLean.Kinetic.ElectricWorkSpectrum
