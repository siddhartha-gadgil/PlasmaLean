/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ProtectedPulsePerformance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# Incident electrons supplied by thermal relaxation in a shaped collar

Time in the relaxation integral is measured in accumulated collision rate.
The crossing measure includes velocity normal to the material and incident
kinetic energy, so an arbitrary nonnegative incoming population can be kept.
-/

public section
noncomputable section
namespace PlasmaLean.Design.CollisionalWallRefill

open Set MeasureTheory Contract
open scoped RealInnerProductSpace

/-- Specular reflection preserves the momentum along a tangent magnetic guide. -/
theorem reflect_pitch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p n b : E) (tangent : ⟪n, b⟫ = 0) :
    ⟪p - (2 * ⟪p, n⟫) • n, b⟫ = ⟪p, b⟫ := by
  simp [inner_sub_left, real_inner_smul_left, tangent]

/-- Explicit source weight on a backwards characteristic, integrated in
optical age from zero at the observed crossing. -/
theorem survival_integral (a : ℝ) :
    (∫ s : ℝ in 0..a, Real.exp (-s)) = 1 - Real.exp (-a) := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-s)) s := by
    convert (((hasDerivAt_id s).neg.exp).neg) using 1 <;> first | rfl | simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -Real.exp (-t))
    (fun s _ => hd s) ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 a)]
  simp
  ring

/-- An angularly arbitrary transported state inherits any common gain
floor on its source segment. The launch contribution may be omitted. -/
theorem source_on_ray {a initial f floor : ℝ} (gain : ℝ → ℝ)
    (age : 0 ≤ a) (start : 0 ≤ initial)
    (finite : IntervalIntegrable (fun s => Real.exp (-s) * gain s) volume 0 a)
    (minorant : ∀ s ∈ Icc 0 a, floor ≤ gain s)
    (transport : f = Real.exp (-a) * initial +
      ∫ s in (0 : ℝ)..a, Real.exp (-s) * gain s) :
    (1 - Real.exp (-a)) * floor ≤ f := by
  have cmp := intervalIntegral.integral_mono_on (μ := volume) age
    (((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable 0 a)
    finite (fun s hs => mul_le_mul_of_nonneg_left (minorant s hs) (Real.exp_pos _).le)
  change (∫ s in (0 : ℝ)..a, Real.exp (-s) * floor) ≤ _ at cmp
  rw [intervalIntegral.integral_mul_const, survival_integral] at cmp
  rw [transport]
  linarith only [cmp, mul_nonneg (Real.exp_pos (-a)).le start]

/-- Integrate the pointwise transported minorant against the positive
energy-crossing measure on momenta and wall points. -/
theorem incoming_floor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (cold actual : X → ℝ) (a : ℝ) (cf : Integrable cold μ) (af : Integrable actual μ)
    (source : ∀ᵐ x ∂μ, (1 - Real.exp (-a)) * cold x ≤ actual x) :
    (1 - Real.exp (-a)) * (∫ x, cold x ∂μ) ≤ ∫ x, actual x ∂μ := by
  simpa only [integral_const_mul] using integral_mono_ae (cf.const_mul _) af source

/-- Common matching conserves ordinary kinetic energy. The relativistic
inequalities relating the trace to that energy bracket the matched temperature
even when the original pressure resides mainly in a rare streaming tail. -/
theorem matched_temperature {U θ : ℝ}
    (coldLo : 3 / 2 * 480652.9902 ≤ U) (coldHi : U ≤ 3 * 480652.9902)
    (matchLo : 3 / 2 * (2 * 1.505e22) * (θ * 1.602176634e-19) ≤ U)
    (matchHi : U ≤ 3 * (2 * 1.505e22) * (θ * 1.602176634e-19)) :
    49 < θ ∧ θ < 200 := by constructor <;> linarith

/-- Electron incidence of the radial Jüttner target using the elementary
speed bound from its one-dimensional momentum integrals. -/
theorem thermal_flux {θ y speed flux : ℝ} (lo : 49 ≤ θ) (ratio : 49 / 512000 ≤ y)
    (ypos : 0 ≤ y) (small : y ≤ 0.0004)
    (radial : 299792458 * Real.sqrt (2 * y / Real.pi) / (1 + 15 * y / 8 + 15 * y ^ 2 / 16) ≤ speed)
    (gross : 1.505e22 * (θ * 1.602176634e-19) * speed ≤ flux) : 2.7e11 < flux := by
  have hs : (0.0078 : ℝ) ≤ Real.sqrt (2 * y / Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_lt_d6, ratio]
  have yy : y ^ 2 ≤ 0.0004 ^ 2 := (sq_le_sq₀ ypos (by norm_num)).mpr small
  have den : 0 < 1 + 15 * y / 8 + 15 * y ^ 2 / 16 := by positivity
  have ub : 1 + 15 * y / 8 + 15 * y ^ 2 / 16 ≤ 1.001 := by linarith only [yy, small]
  have sp : 2.33e6 ≤ speed := le_trans (by
    apply (le_div_iff₀ den).mpr
    linarith only [hs, ub]) radial
  nlinarith only [gross, sp, lo, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr sp)]

/-- A lower Padé bound for the fraction regenerated at any nonnegative age. -/
theorem refill_fraction {a : ℝ} (ha : 0 ≤ a) :
    a / (1 + a) ≤ 1 - Real.exp (-a) := by
  rw [Real.exp_neg]
  have h : 1 + a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
  have h₁ : 0 < 1 + a := by linarith
  field_simp [h₁.ne', (Real.exp_pos a).ne']
  linarith

/-- At three ns with the stated one-per-second relaxation, even the
regenerated electrons alone exceed the measured wall ceiling. -/
theorem early_incidence {q target : ℝ} (warm : 2.7e11 ≤ target)
    (compare : (1 - Real.exp (-(3e-9))) * target - 50 ≤ q) : 750 < q := by
  have h := refill_fraction (a := 3e-9) (by norm_num)
  have pos : 0 ≤ 1 - Real.exp (-(3e-9)) := le_trans (by norm_num) h
  nlinarith only [compare, mul_nonneg (sub_nonneg.mpr warm) pos, h]

/-- Chemical-potential normalization cancels when the two radial
partition functions are compared. Here the variable is the ratio of the
44 eV to 223 eV leading nonrelativistic partition factors. -/
theorem radial_minorant {ratio penalty : ℝ} (pos : 0 ≤ ratio)
    (square : ratio ^ 2 = (44 / 223 : ℝ) ^ 3)
    (tilt : 0.988 ≤ penalty) : 0.085 < penalty * ratio / 1.001 := by
  have hr : (0.087 : ℝ) < ratio := by
    by_contra! small
    nlinarith only [square, mul_nonneg (sub_nonneg.mpr small) (by linarith : 0 ≤ ratio + 0.087)]
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1.001)).mpr
  linarith only [hr, mul_le_mul_of_nonneg_right tilt pos]

/-- Gamma integrals of orders three and four have these relative tails
above ten times the temperature. -/
theorem truncated_tail :
    (1 + 10 + 50 + 1000 / 6 : ℝ) * Real.exp (-10) < 0.012 := by
  rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
  have h := Real.exp_one_gt_d9
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
    (show (2.7 : ℝ) ≤ Real.exp 1 by linarith) 10
  rw [← Real.exp_natCast_mul] at hp
  norm_num at hp
  linarith

/-- Only electrons in the bounded shell need be followed. Their
unfolded travel length in fifty ns fits in a 0.63 m collar. -/
theorem shell_clearance {v : ℝ} (energy : 9.109e-31 * v ^ 2 ≤
    2 * 440 * 1.602176634e-19) : v * 50e-9 < 0.63 := by
  by_contra! h
  have hv : 1.26e7 ≤ v := by linarith
  nlinarith only [energy, mul_nonneg (sub_nonneg.mpr hv) (by linarith : 0 ≤ v + 1.26e7)]

/-- The bounded shell in the measured drifting gain already gives a
power violation for arbitrary pre-existing angular distributions. -/
theorem measured_collar_power {Q shell : ℝ}
    (radial : 0.085 * 0.988 * 1e22 * (44 * 1.602176634e-19) * 2.2e6 ≤ shell)
    (crossing : (1 - Real.exp (-(50e-9))) * shell ≤ Q) : 650 < Q := by
  have h := refill_fraction (a := 50e-9) (by norm_num)
  have hp : 0 ≤ 1 - Real.exp (-(50e-9)) := le_trans (by norm_num) h
  nlinarith only [h, crossing, mul_nonneg (sub_nonneg.mpr radial) hp]

/-- During the full 1.5 s cold preparation the regenerated contribution
is substantial both at the end and when averaged over the gate. -/
theorem gate_exposure :
    0.75 < 1 - Real.exp (-(1.5)) ∧
    0.465 < (∫ t in (0 : ℝ)..1.5, 1 - Real.exp (-t)) / 1.5 := by
  have lo : 4 < Real.exp 1.5 := by
    rw [show (1.5 : ℝ) = 1 + 0.5 by norm_num, Real.exp_add]
    have half : (1.5 : ℝ) ≤ Real.exp 0.5 := by linarith only [Real.add_one_le_exp 0.5]
    nlinarith only [Real.exp_one_gt_d9, half,
      mul_nonneg (sub_nonneg.mpr Real.exp_one_gt_d9.le) (sub_nonneg.mpr half)]
  have hi : Real.exp 1.5 < 5 := by
    have base : Real.exp 1 < 2.8 := by linarith only [Real.exp_one_lt_d9]
    have cube := pow_le_pow_left₀ (Real.exp_pos 1).le base.le 3
    rw [← Real.exp_natCast_mul] at cube
    have sq : Real.exp 1.5 ^ 2 = Real.exp (3 * 1) := by
      rw [sq, ← Real.exp_add]
      norm_num
    by_contra! opposite
    nlinarith only [sq, cube, mul_nonneg (sub_nonneg.mpr opposite)
      (show 0 ≤ Real.exp 1.5 + 5 by positivity)]
  have ex := Real.exp_pos 1.5
  have surv : 0.2 < Real.exp (-(1.5)) ∧ Real.exp (-(1.5)) < 0.25 := by
    rw [Real.exp_neg, ← one_div]
    constructor
    · apply (lt_div_iff₀ ex).mpr
      linarith
    · apply (div_lt_iff₀ ex).mpr
      linarith
  have normInt : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume 0 1.5 :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ))
    (continuous_const.intervalIntegrable _ _) normInt,
    intervalIntegral.integral_const, survival_integral]
  norm_num
  constructor <;> linarith only [surv.1, surv.2]

/-- The same phase-space comparison excludes the actual predeclared pulse. -/
theorem no_operating_pulse {V : NNReal} {history : PulseHistory 1.5} {q target : ℝ}
    (warm : 2.7e11 ≤ target)
    (compare : (1 - Real.exp (-(3e-9))) * target - 50 ≤ q)
    (measured : q ≤ history.wallHeatFlux (3e-9)) :
    ¬ FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) history := by
  intro met
  have ht : (3e-9 : ℝ) ∈ Icc 0 1.5 := by constructor <;> norm_num
  have cap := ((met.maintained.2.wall _ ht).2).2
  change history.wallHeatFlux (3e-9) ≤ 600 at cap
  linarith only [early_incidence warm compare, measured, cap]

end PlasmaLean.Design.CollisionalWallRefill
