/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.SpatialCollar
public import PlasmaLean.Design.ExteriorBurnBudget
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Finite fusion yield in a cold reacting D/T reservoir -/

public section
namespace PlasmaLean.Design.ColdFuelYield

open Set Contract

/-- The actual ash energy and the decrease in charged count up to the
bootstrap threshold keep the matched temperature below 201 eV. -/
theorem temperature_bound {b θ energy : ℝ} (burn : b ≤ 5e15)
    (positive : 0 ≤ θ)
    (matched : 1.5 * (2 * 1.505e22 - b) * 1.602176634e-16 * θ ≤ energy)
    (ledger : energy ≤ 3 * 480652.9902 + (6700 * 1.602176634e-16) * b) :
    θ < 0.201 := by
  have count : (2 * 1.505e22 - 5e15) * θ ≤ (2 * 1.505e22 - b) * θ :=
    mul_le_mul_of_nonneg_right (by linarith) positive
  linarith

/-- On accepted fuel the exact and classical kinetic energies are close. -/
theorem accepted_energy_proxy {k mass proxy : ℝ} (nonnegative : 0 ≤ k)
    (accepted : k ≤ 200) (heavy : 1800000 ≤ mass)
    (shell : 2 * mass * proxy = k * (2 * mass + k)) : proxy ≤ 1.000056 * k := by
  have cap : k ≤ 0.000112 * mass := by linarith
  have bound := mul_le_mul_of_nonneg_left cap nonnegative
  by_contra! large
  have bad := mul_lt_mul_of_pos_left large (by linarith : 0 < 2 * mass)
  nlinarith

/-- Squared Gaussian partition comparison for one eligible thermal draw. -/
theorem draw_moment {θ moment : ℝ} (temperature : θ ≤ 0.201)
    (gaussian : moment ^ 2 * (1 - 4.5 * θ) ^ 3 ≤ 1.000056 ^ 3) :
    moment < 35 := by
  have cube := pow_le_pow_left₀ (by norm_num : 0 ≤ 1 - 4.5 * (0.201 : ℝ))
    (show 1 - 4.5 * (0.201 : ℝ) ≤ 1 - 4.5 * θ by linarith) 3
  have lower := mul_le_mul_of_nonneg_left cube (sq_nonneg moment)
  nlinarith [sq_nonneg (moment - 35)]

/-- Acceptance requires at least 8 keV in the sum of lab kinetic energies. -/
theorem accepted_exponential {d t : ℝ} (threshold : 8 ≤ d + t) :
    1 ≤ Real.exp (-36) * (Real.exp (4.5 * d) * Real.exp (4.5 * t)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
  linarith

theorem boltzmann_factor : Real.exp (-36) < 2.32e-16 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have hp := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : 36 ≠ 0)
  calc
    (2.32e-16 : ℝ)⁻¹ ≤ 2.7182818283 ^ 36 := by norm_num
    _ < Real.exp 1 ^ 36 := hp
    _ = Real.exp 36 := by
      simpa only [Nat.cast_ofNat, mul_one] using (Real.exp_natCast_mul 36 1).symm

/-- Over the full gate the homogeneous yield is below 4.35e10 per cubic metre. -/
theorem homogeneous_yield {b : ℝ}
    (kinetic : b ≤ 1.5 * 1.8e-21 * (35 * (1.505e22 / 2)) ^ 2 * Real.exp (-36)) :
    b < 4.35e10 := by linarith [boltzmann_factor]

/-- Continuous cumulative burn cannot reach a threshold if the estimate
available up to its first crossing is strictly smaller. -/
theorem bootstrap {b : ℝ → ℝ} {T cap estimate : ℝ} (gate : 0 ≤ T)
    (cont : ContinuousOn b (Icc 0 T)) (start : b 0 = 0) (pos : 0 < cap)
    (margin : estimate < cap)
    (cold : ∀ t ∈ Icc 0 T, b t ≤ cap → b t ≤ estimate) :
    b T ≤ estimate := by
  by_cases reached : cap ≤ b T
  · obtain ⟨τ, hτ, eq⟩ := intermediate_value_Icc gate cont
      (show cap ∈ Icc (b 0) (b T) from ⟨by linarith, reached⟩)
    have low := cold τ hτ eq.le
    linarith
  · exact cold T ⟨gate, le_rfl⟩ (le_of_not_ge reached)

/-- Separate characteristics with measured, common cold upper envelopes. -/
theorem spatial_yield {b : ℝ}
    (kinetic : b ≤ 1.5 * 1.8e-21 * (40 * (1.505e22 / 2)) ^ 2 * Real.exp (-36)) :
    b < 5.68e10 := by linarith [boltzmann_factor]

/-- Cost of a uniform relative count total-variation error in both
parents, using the peak microscopic kernel. -/
theorem transfer_error {δ : ℝ} (positive : 0 ≤ δ) (small : δ ≤ 1e-8) :
    1.5 * 1.8e-21 * (1.505e22 / 2) ^ 2 * (2 * δ + δ ^ 2) < 6.12e-5 * 5e19 := by
  have sq := pow_le_pow_left₀ positive small 2
  linarith

/-- Volume ratios for two circular-torus cuts in the given weak shaped
vessel, including the worst permitted tritium in both transition regions. -/
theorem annulus_volume :
    1.27 < ((0.9999995 : ℝ) ^ 2 - 0.6600005 ^ 2) / 0.66 ^ 2 ∧
    150.5 * ((0.6600005 : ℝ) ^ 2 - 0.66 ^ 2 + 1.0000001 ^ 2 - 0.9999995 ^ 2) /
      0.66 ^ 2 < 0.000643 := by norm_num

/-- A signed, zero-net tritium flux across the protected cuts permits
tritium in the transition to burn at most once, regardless of its rate. -/
theorem tritium_inventory {initial loaded final burned : ℝ}
    (balance : final = initial + loaded - burned) (remaining : 0 ≤ final) :
    burned ≤ initial + loaded := by linarith

/-- The cold annulus and all exceptional tritons give a whole-device
birth ceiling in units of the initially protected hot pair count. -/
theorem exterior_yield {β cold exceptions total : ℝ} (vol : 0 ≤ β)
    (homogeneous : cold ≤ 8.7e-10 * β) (inventory : exceptions ≤ 0.001)
    (sum : total = cold + exceptions) : total ≤ 1e-9 * β + 0.001 := by linarith

/-- The native gain ledger at 1.583 cannot close even after allowing
the entire exceptional tritium budget to react. -/
theorem gain_ledger_gap {β b y : ℝ} (annulus : 1.27 ≤ β) (positive : 0 ≤ b)
    (core : b ≤ 0.024942126161) (outer : y ≤ 1e-9 * β + 0.001) :
    17589 * b + (17589 + 1.583 * 3562) * y <
      1.583 * (90 + β * (84 + 3013 * b)) := by
  have slope : 0 ≤ 1.583 * (84 + 3013 * b) - (17589 + 1.583 * 3562) * 1e-9 := by
    linarith
  have product := mul_le_mul_of_nonneg_right annulus slope
  linarith

/-- A dense, cold fuel annulus with the stated yield ceiling cannot reach
the finite-pulse gain target on the measured whole-device energy accounts. -/
theorem no_operating_pulse {s : PulseSpec} {h : PulseHistory s.duration}
    (goal : s.goal = .absorbedGain 1.69 (by norm_num))
    {β b y outer paid unit : ℝ} (scale : 0 < unit)
    (volume : 1.27 ≤ β) (burn : b ∈ Set.Icc 0 0.024942126161)
    (fuel : y ≤ 1e-9 * β + 0.001) (press : 84 + 3013 * b ≤ outer)
    (budget : 90 + β * outer ≤ paid + 3562 * y)
    (charge : paid * unit =
      (h.startupAbsorbed : ℝ) + ((h.volume 1).aux.total s.duration))
    (yieldBound : h.fusion.total s.duration ≤ (17589 * (b + y)) * unit) :
    ¬ FinitePulsePerformance s h := by
  intro met
  unfold FinitePulsePerformance at met
  rw [goal] at met
  have bounds := met.2
  change 0 ≤ _ ∧ 0 ≤ _ ∧ 0 < _ ∧ _ ≤ _ at bounds
  obtain ⟨_, _, pos, output⟩ := bounds
  have gap := gain_ledger_gap volume burn.1 burn.2 fuel
  have floor := mul_le_mul_of_nonneg_left press (show 0 ≤ β by linarith)
  have numerical : 17589 * (b + y) < 1.583 * paid := by
    linarith only [gap, floor, budget]
  have ltOutput := mul_lt_mul_of_pos_right numerical scale
  rw [mul_assoc (1.583 : ℝ) paid unit, charge] at ltOutput
  linarith only [pos, yieldBound, ltOutput, output]

end PlasmaLean.Design.ColdFuelYield
