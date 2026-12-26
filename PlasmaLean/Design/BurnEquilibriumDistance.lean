/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.PressureEnergyRigidity
public import PlasmaLean.Design.ProtectedPulsePerformance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Magnetic distance from static equilibrium during a cold-edge burn

A compact radial displacement tests the difference of the hot and cold
pressures, allowing arbitrary pressure between them. Its logarithmic return
profile saturates the radial shear bound. In the magnetic estimates the real
Hilbert norm can be the volume-normalized L² field norm on the physical bore. -/

public section
noncomputable section
namespace PlasmaLean.Design.BurnEquilibriumDistance
open Set Contract ProtectedPulsePerformance
open scoped RealInnerProductSpace NNReal

/-- On the outer annulus f(r)=r log(c/r) makes f/r−f' exactly one. -/
theorem return_derivative (c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => x * (Real.log c - Real.log x))
      ((Real.log c - Real.log r) - 1) r := by
  convert (hasDerivAt_id r).mul ((Real.hasDerivAt_log hr.ne').const_sub (Real.log c)) using 1
  · rfl
  · simp [hr.ne']
    ring

/-- A lower bound for the shear derivative limits the value of f(b)/b
reachable by any profile vanishing at c. Here g=f/r and the bound is −K/r. -/
theorem return_capacity {g : ℝ → ℝ} {b c K : ℝ} (hb : 0 < b) (hbc : b ≤ c)
    (h : ContinuousOn g (Icc b c)) (edge : g c = 0)
    (shear : ∀ r ∈ Ioo b c, ∃ dg, HasDerivAt g dg r ∧ -K / r ≤ dg) :
    g b ≤ K * Real.log (c / b) := by
  have pos (x : ℝ) (hx : x ∈ Icc b c) : 0 < x := hb.trans_le hx.1
  have regular := h.add ((continuousOn_const (c := K)).mul
    (Real.continuousOn_log.mono (fun x hx => (pos x hx).ne')))
  have comparison : MonotoneOn (fun x => g x + K * Real.log x) (Icc b c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) regular
    · intro r hr
      rw [interior_Icc] at hr
      obtain ⟨_, hd, _⟩ := shear r hr
      have d := hd.add ((Real.hasDerivAt_log (hb.trans hr.1).ne').const_mul K)
      exact d.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      obtain ⟨dg, hd, bound⟩ := shear r hr
      have der := hd.add ((Real.hasDerivAt_log (hb.trans hr.1).ne').const_mul K)
      change 0 ≤ deriv (g + fun y => K * Real.log y) r
      rw [der.deriv]
      linarith only [show -(K * r⁻¹) ≤ dg by simpa [div_eq_mul_inv] using bound]
  have res := comparison (left_mem_Icc.mpr hbc) (right_mem_Icc.mpr hbc) hbc
  rw [Real.log_div (hb.trans_le hbc).ne' hb.ne']
  dsimp only at res
  rw [edge, zero_add] at res
  linarith

/-- Integral midpoint lower bound for the logarithm. Its derivative comparison
is nonnegative on [1,x], including at x=1. -/
theorem log_ratio_floor {x : ℝ} (hx : 1 ≤ x) : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let F := fun r : ℝ => Real.log r - 2 * (r - 1) / (r + 1)
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt F
      (r⁻¹ - 4 / (r + 1) ^ 2) r := by
    have h := (Real.hasDerivAt_log hr.ne').sub
      ((((hasDerivAt_id r).sub_const 1).const_mul 2).div ((hasDerivAt_id r).add_const 1)
        (by change r + 1 ≠ 0; positivity))
    convert h using 1
    · rfl
    · dsimp
      ring
  have inc : MonotoneOn F (Icc 1 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro r hr
      exact (d r (zero_lt_one.trans_le hr.1)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      exact (d r (zero_lt_one.trans hr.1)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hp := zero_lt_one.trans hr.1
      rw [(d r hp).deriv, sub_nonneg, inv_eq_one_div]
      apply (div_le_div_iff₀ (by positivity) hp).mpr
      nlinarith only [sq_nonneg (r - 1)]
  have endpts := inc (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  simpa [F] using endpts

/-- For the physical bore b=.80ℓ, c=.99ℓ the certified fraction a²/c²
exceeds .277 and the hot disk a lies strictly inside .65ℓ. -/
theorem bore_fraction :
    let a₂ : ℝ := 2 * 0.8 ^ 2 * Real.log (0.99 / 0.8)
    0.277 < a₂ / 0.99 ^ 2 ∧ a₂ < 0.65 ^ 2 := by
  dsimp only
  have lo := log_ratio_floor (x := (0.99 / 0.8 : ℝ)) (by norm_num)
  have hi := Real.log_le_sub_one_of_pos (x := (0.99 / 0.8 : ℝ)) (by norm_num)
  norm_num at lo hi ⊢
  constructor <;> linarith only [lo, hi]

/-- In the return region the straight radial multiplier has eigenvalues
1, −1, 2z−1 with z=log(c/r). Its pressure weight has the cold sign. -/
theorem return_stress_weights {b c r : ℝ} (hb : 0 < b) (hr : r ∈ Icc b c)
    (width : c ≤ 1.5 * b) :
    |2 * Real.log (c / r) - 1| ≤ 1 ∧ 2 * Real.log (c / r) - 1 ≤ 0 := by
  have hp := hb.trans_le hr.1
  have one : 1 ≤ c / r := (le_div_iff₀ hp).mpr (by simpa using hr.2)
  have upper : c / r ≤ 1.5 := (div_le_iff₀ hp).mpr (by linarith only [width, hr.1])
  have lo := Real.log_nonneg one
  have hi := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le one)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

/-- The magnetic quadratic stress changes continuously in the RMS field.
No gradient bound, current bound or sign of the stress multiplier is needed. -/
theorem magnetic_stress_price {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (H b : E) :
    |⟪H + b, A (H + b)⟫ - ⟪H, A H⟫| ≤ ‖A‖ * (2 * ‖H‖ * ‖b‖ + ‖b‖ ^ 2) := by
  have one (x y : E) : |⟪x, A y⟫| ≤ ‖A‖ * (‖x‖ * ‖y‖) := by
    calc
      _ ≤ ‖x‖ * ‖A y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg x)
      _ = _ := by ring
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  rw [show ⟪H, A H⟫ + ⟪H, A b⟫ + (⟪b, A H⟫ + ⟪b, A b⟫) - ⟪H, A H⟫ =
    ⟪H, A b⟫ + (⟪b, A H⟫ + ⟪b, A b⟫) by ring]
  linarith only [abs_add_le (⟪H, A b⟫) (⟪b, A H⟫ + ⟪b, A b⟫),
    abs_add_le (⟪b, A H⟫) (⟪b, A b⟫), one H b, one b H, one b b]

/-- Perturb a measured pressure contrast and allow an independently bounded
extra stress in the compact weak test. Any candidate field B in this RMS
neighborhood of the pulse must pay the combined tolerance. -/
theorem necessary_error_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (H pulse B : E) {μ fraction gap err price : ℝ}
    (hm : 0 < μ) (weight : 0 ≤ fraction) {dp : ℝ} (measurement : gap - err ≤ dp)
    (balance : |2 * μ * fraction * dp + (⟪B, A B⟫ - ⟪H, A H⟫)| ≤ 2 * μ * price) :
    let d := ‖B - pulse‖ + ‖pulse - H‖
    2 * μ * fraction * (gap - err) ≤ 2 * μ * price + ‖A‖ * (2 * ‖H‖ * d + d ^ 2) := by
  have mag := magnetic_stress_price A H (B - H)
  rw [add_sub_cancel] at mag
  have tri := norm_sub_le_norm_sub_add_norm_sub B pulse H
  have lower := (abs_le.mp mag).1
  have upper := (abs_le.mp balance).2
  have sq := mul_self_le_mul_self (norm_nonneg (B - H)) tri
  have linear := mul_le_mul_of_nonneg_left tri (show 0 ≤ 2 * ‖H‖ by positivity)
  have mulBound := mul_le_mul_of_nonneg_left (add_le_add linear sq) (norm_nonneg A)
  have pressure := mul_le_mul_of_nonneg_left measurement (show 0 ≤ 2 * μ * fraction by positivity)
  dsimp only
  linarith only [pressure, lower, upper, mulBound]

/-- Normalize the measured pressure and magnetic error budget to SI units using
the actual guide, the bore test and the measured magnetic response in the pulse. -/
theorem bore_error_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (H pulse B : E) {μ f gap err price dp : ℝ} (hm : 0 < μ)
    (frac : 0.277 ≤ f) (hg : 0 ≤ gap - err) (measured : gap - err ≤ dp)
    (op : ‖A‖ ≤ 1.000001) (guide : ‖H‖ ≤ 5.01) (response : ‖pulse - H‖ ≤ 0.001)
    (weakTest : |2 * μ * f * dp + (⟪B, A B⟫ - ⟪H, A H⟫)| ≤ 2 * μ * price) :
    let d := ‖B - pulse‖ + 0.001
    2 * μ * 0.277 * (gap - err) ≤ 2 * μ * price + 1.000001 * (2 * 5.01 * d + d ^ 2) := by
  have h := necessary_error_budget A H pulse B hm (by linarith only [frac] : 0 ≤ f)
    measured weakTest
  dsimp only at h ⊢
  calc
    _ ≤ 2 * μ * f * (gap - err) := by gcongr
    _ ≤ _ := h
    _ ≤ _ := by gcongr

/-- A pressure-matched cold edge reaches a 559 kPa contrast at the core gate.
Even allowing 10 kPa errors in each pressure mean, 36 mT of RMS field error
in addition to 1 mT of actual guide response is insufficient. -/
theorem dense_gate_distance {μ d : ℝ} (hm : 1.25e-6 ≤ μ) (hd : 0 ≤ d)
    (cost : 2 * μ * 0.277 * (559347 - 20000) ≤
      1.000001 * (2 * 5.01 * (d + 0.001) + (d + 0.001) ^ 2)) : 0.036 < d := by
  by_contra! h
  have hs := mul_self_le_mul_self (show 0 ≤ d + 0.001 by linarith) (by linarith : d + 0.001 ≤ 0.037)
  linarith only [cost, hm, h, hs]

/-- The dilute wall at the same gate requires more than 69 mT of RMS error
even after the same two 10 kPa pressure allowances and 1 mT guide response. -/
theorem dilute_gate_distance {μ d : ℝ} (hm : 1.25e-6 ≤ μ) (hd : 0 ≤ d)
    (cost : 2 * μ * 0.277 * (1039999 - 20000) ≤
      1.000001 * (2 * 5.01 * (d + 0.001) + (d + 0.001) ^ 2)) : 0.069 < d := by
  by_contra! h
  have hs := mul_self_le_mul_self (show 0 ≤ d + 0.001 by linarith) (by linarith : d + 0.001 ≤ 0.070)
  linarith only [cost, hm, h, hs]

/-- The operational 1.5-second hot-core density and temperature floors exclude
even this smaller field discrepancy throughout the dilute-edge pulse. -/
theorem dilute_flattop_distance {μ d : ℝ} (hm : 1.25e-6 ≤ μ) (hd : 0 ≤ d)
    (cost : 2 * μ * 0.277 * (429000 - 1 - 20000) ≤
      1.000001 * (2 * 5.01 * (d + 0.001) + (d + 0.001) ^ 2)) : 0.027 < d := by
  by_contra! h
  have hs := mul_self_le_mul_self (show 0 ≤ d + 0.001 by linarith) (by linarith : d + 0.001 ≤ 0.028)
  linarith only [cost, hm, h, hs]

/-- There is no static magnetic witness within 27 mT of the dilute operating
history which fits both protected pressure measurements to within 10 kPa each.
The transition and the wall of the proposed equilibrium are unrestricted. -/
theorem no_close_operating_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (H pulse : E) {μ f : ℝ} (hm : 1.25e-6 ≤ μ)
    (frac : 0.277 ≤ f) (op : ‖A‖ ≤ 1.000001) (guide : ‖H‖ ≤ 5.01)
    (response : ‖pulse - H‖ ≤ 0.001) :
    ¬ ∃ (B : E) (hot cold : ℝ), ‖B - pulse‖ ≤ 0.027 ∧
      429000 - 10000 ≤ hot ∧ cold ≤ 1 + 10000 ∧
      2 * μ * f * (hot - cold) + (⟪B, A B⟫ - ⟪H, A H⟫) = 0 := by
  rintro ⟨B, hot, cold, close, hh, hc, equilibrium⟩
  have h := bore_error_budget A H pulse B (gap := 429000 - 1) (err := 20000) (price := 0)
    (by linarith only [hm]) frac (by norm_num) (by linarith only [hh, hc] :
      429000 - 1 - 20000 ≤ hot - cold) op guide response (by rw [equilibrium]; simp)
  exact (not_lt_of_ge close) (dilute_flattop_distance hm (norm_nonneg _) (by simpa using h))

/-- Lab pressure from the three thermal profile measurements in the operating
contract, in Pa. The measured temperatures are pressure temperatures in keV. -/
@[expose] def profilePressure (h : PulseHistory 1.5) (r t : ℝ) : ℝ :=
  let partialP (i : PulseSpecies) :=
    ((h.volume r).species i).density t * ((h.volume r).species i).temperature t
  Fusion.keV * (partialP .deuterium + partialP .tritium + partialP .electron)

/-- The declared floors alone imply this pressure at each core readout. -/
theorem core_profile_pressure {V : ℝ≥0} {h : PulseHistory 1.5} {r t : ℝ}
    (meets : FinitePulsePerformance (operatingPoint V) h)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5) :
    429000 ≤ profilePressure h r t := by
  have prod (i : PulseSpecies) :
      (densityTarget i : ℝ) * temperatureTarget i ≤
      ((h.volume r).species i).density t * ((h.volume r).species i).temperature t := by
    obtain ⟨n, θ⟩ := meets.maintained.2.core r hr t ht i
    change (densityTarget i : ℝ) ≤ _ at n
    change temperatureTarget i ≤ _ at θ
    exact mul_le_mul n θ (by cases i <;> norm_num [temperatureTarget]) ((densityTarget i).2.trans n)
  have hs := add_le_add (add_le_add (prod .deuterium) (prod .tritium)) (prod .electron)
  norm_num [densityTarget, temperatureTarget] at hs
  unfold profilePressure Fusion.keV
  linarith only [hs]

/-- An operating history with the dilute annular pressure readout cannot also
be explained by a nearby static field at any time its bore data obey these
bounds. The hot readout supplies a lower bound on the trial equilibrium's hot
weighted pressure up to the experimental tolerance (ash may add pressure). -/
theorem performance_excludes_close_static {V : ℝ≥0} {h : PulseHistory 1.5} {r t : ℝ}
    (meets : FinitePulsePerformance (operatingPoint V) h)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (H pulse : E) {μ f : ℝ} (hm : 1.25e-6 ≤ μ)
    (frac : 0.277 ≤ f) (op : ‖A‖ ≤ 1.000001) (guide : ‖H‖ ≤ 5.01)
    (response : ‖pulse - H‖ ≤ 0.001) :
    ¬ ∃ (B : E) (hot cold : ℝ), ‖B - pulse‖ ≤ 0.027 ∧
      profilePressure h r t - 10000 ≤ hot ∧ cold ≤ 1 + 10000 ∧
      2 * μ * f * (hot - cold) + (⟪B, A B⟫ - ⟪H, A H⟫) = 0 := by
  rintro ⟨B, hot, cold, close, hh, hc, equilibrium⟩
  have hp := core_profile_pressure meets hr ht
  exact no_close_operating_witness A H pulse hm frac op guide response
    ⟨B, hot, cold, close, by linarith only [hp, hh], hc, equilibrium⟩

/-- Independently of the choice of pressure in the transition, the field of
the pulse with at most 1 mT guide response has a large signed weak residual
in pressure units. This also prices any extra stress that supplies the balance. -/
theorem gate_stress_defect {μ contrast price : ℝ} (hm : 1.25e-6 ≤ μ)
    (budget : 2 * μ * 0.277 * contrast ≤
      2 * μ * price + 1.000001 * (2 * 5.01 * 0.001 + 0.001 ^ 2)) :
    (559347 ≤ contrast → 150000 < price) ∧ (1039999 ≤ contrast → 283000 < price) := by
  have hpos : 0 < μ := by linarith only [hm]
  constructor <;> intro hc <;> by_contra! hp
  · nlinarith only [budget, mul_nonneg (sub_nonneg.mpr hc) hpos.le,
      mul_nonneg (sub_nonneg.mpr hp) hpos.le, hm]
  · nlinarith only [budget, mul_nonneg (sub_nonneg.mpr hc) hpos.le,
      mul_nonneg (sub_nonneg.mpr hp) hpos.le, hm]

end PlasmaLean.Design.BurnEquilibriumDistance
