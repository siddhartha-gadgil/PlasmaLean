/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Gaussian displacement packets at a magnetic sheet

In the width convention used here, the squared normalized profile is a
Gaussian of variance W/2. Its reduced interface energy is the normal-stress
term plus the parallel localization and transverse magnetic costs. The
finite-width choice below works also when the transverse cost vanishes.
The geometric derivation of the actual three-dimensional trial upper bounds
and admissibility of the displacements are external inputs.
-/

public section
noncomputable section

namespace PlasmaLean.Stability.SheetPacketEnergy

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

/-- Reduced energy of a Gaussian with squared-profile variance W/2. -/
def gaussianEnergy (S A C W : ℝ) : ℝ := S + A / (2 * W) + C * W / 2

/-- The logarithmic derivative of the displacement amplitude is minus y/W.
The constant Z can be chosen to normalize its squared integral. -/
theorem gaussian_profile_derivative {W : ℝ} (hW : 0 < W) (Z y : ℝ) :
    HasDerivAt (fun x : ℝ => Z * Real.exp (-x ^ 2 / (2 * W)))
      ((-y / W) * (Z * Real.exp (-y ^ 2 / (2 * W)))) y := by
  convert ((((hasDerivAt_id y).pow 2).neg.div_const (2 * W)).exp.const_mul Z) using 1
  · funext x
    rfl
  · change (-y / W) * (Z * Real.exp (-y ^ 2 / (2 * W))) =
      Z * (Real.exp (-y ^ 2 / (2 * W)) * (-((2 : ℝ) * y ^ (2 - 1) * 1) / (2 * W)))
    field_simp [hW.ne']
    ring

/-- Actual second moment of the normalized squared Gaussian envelope. -/
theorem gaussian_second_moment (v : ℝ≥0) :
    (∫ y : ℝ, y ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

/-- Integration of the magnetic and localization energy densities against
the normalized Gaussian gives the stated reduced energy exactly. -/
theorem gaussian_integral_energy (S A C W : ℝ) (hW : 0 < W) :
    S + (∫ y : ℝ, (A / W ^ 2 + C) * y ^ 2 ∂gaussianReal 0 (W / 2).toNNReal) =
      gaussianEnergy S A C W := by
  rw [integral_const_mul, gaussian_second_moment, Real.coe_toNNReal', max_eq_left (by positivity)]
  unfold gaussianEnergy
  field_simp [hW.ne']
  ring

/-- The two-sided direction gauge turns the product of the two
oscillator coefficients into the square of the transverse Lie bracket. -/
theorem gauge_gram_identity {bMinus bPlus ellMinus ellPlus : ℝ}
    (gauge : bMinus * ellMinus + bPlus * ellPlus = 0) :
    (bMinus ^ 2 + bPlus ^ 2) * (ellMinus ^ 2 + ellPlus ^ 2) =
      (bMinus * ellPlus - bPlus * ellMinus) ^ 2 := by
  linear_combination (bMinus * ellMinus + bPlus * ellPlus) * gauge

/-- The explicit width A/(-S) needs no division by the transverse cost. -/
theorem gaussian_negative_from_bracket {S A C L : ℝ} (hA : 0 < A)
    (hgram : A * C = L ^ 2) (hadverse : S + |L| < 0) :
    0 < A / (-S) ∧ gaussianEnergy S A C (A / (-S)) < 0 := by
  have hs : S < 0 := by linarith [abs_nonneg L]
  have hdiff : |L| < -S := by linarith
  have hsq := mul_pos (sub_pos.mpr hdiff) (show 0 < -S + |L| by linarith [abs_nonneg L])
  have hneg : L ^ 2 - S ^ 2 < 0 := by nlinarith [sq_abs L]
  have he : gaussianEnergy S A C (A / (-S)) = (L ^ 2 - S ^ 2) / (2 * (-S)) := by
    rw [← hgram]
    unfold gaussianEnergy
    field_simp [hA.ne', hs.ne]
    ring
  exact ⟨div_pos hA (neg_pos.mpr hs),
    he ▸ div_neg_of_neg_of_pos hneg (mul_pos (by norm_num) (neg_pos.mpr hs))⟩

/-- Vanishing transverse shear still gives a strictly negative value at a
finite width; no limiting Gaussian of infinite width is needed. -/
theorem zero_shear_fixture : gaussianEnergy (-1) 1 0 1 = -(1 / 2) := by
  norm_num [gaussianEnergy]

/-- The sign threshold is sharp for the normalized model with A=C=1. -/
theorem threshold_fixture {W : ℝ} (hW : 0 < W) : 0 ≤ gaussianEnergy (-1) 1 1 W := by
  unfold gaussianEnergy
  field_simp [hW]
  nlinarith [sq_nonneg (W - 1)]

variable {ι : Type*} {F : Filter ι} {actual trial inertia : ι → ℝ} {E : ℝ}

/-- An eventual upper comparison with convergent trial values transfers a
strictly negative limit to negative physical energies at finite indices. -/
theorem eventually_negative_of_trial (hE : E < 0) (upper : ∀ᶠ i in F, actual i ≤ trial i)
    (limit : Tendsto trial F (𝓝 E)) : ∀ᶠ i in F, actual i < 0 := by
  filter_upwards [upper, limit.eventually_lt_const hE] with i hi ht
  exact hi.trans_lt ht

/-- At a nontrivial limiting filter, a strict negative limiting upper
trial supplies an actual admissible index with negative energy. -/
theorem exists_negative_of_trial [F.NeBot] (hE : E < 0)
    (upper : ∀ᶠ i in F, actual i ≤ trial i) (limit : Tendsto trial F (𝓝 E)) :
    ∃ i, actual i < 0 := (eventually_negative_of_trial hE upper limit).exists

/-- Positive inertia tending to zero and a strictly negative limiting
upper comparison imply energy/inertia quotients tending to minus infinity. -/
theorem quotient_tendsto_atBot (hE : E < 0) (upper : ∀ᶠ i in F, actual i ≤ trial i)
    (limit : Tendsto trial F (𝓝 E)) (positive : ∀ᶠ i in F, 0 < inertia i)
    (massLimit : Tendsto inertia F (𝓝 0)) :
    Tendsto (fun i => actual i / inertia i) F atBot := by
  apply tendsto_atBot.2
  intro M
  have mass : Tendsto (fun i => M * inertia i) F (𝓝 0) := by
    simpa using massLimit.const_mul M
  have hleft : E < E / 2 := by linarith
  have hright : E / 2 < 0 := by linarith
  filter_upwards [upper, limit.eventually_lt_const hleft, positive,
    mass.eventually (eventually_gt_nhds hright)] with i hi ht hm hs
  exact (div_le_iff₀ hm).2 (hi.trans (ht.trans hs).le)

/-- Combined physical implication at the finite Gaussian width: any
convergent admissible upper trials and vanishing positive inertia at that
width exclude nonnegative energy and give unbounded-below quotients. -/
theorem adverse_packet_instability [F.NeBot] {S A C L : ℝ} (hA : 0 < A)
    (hgram : A * C = L ^ 2) (hadverse : S + |L| < 0)
    (upper : ∀ᶠ i in F, actual i ≤ trial i)
    (limit : Tendsto trial F (𝓝 (gaussianEnergy S A C (A / (-S)))))
    (positive : ∀ᶠ i in F, 0 < inertia i) (massLimit : Tendsto inertia F (𝓝 0)) :
    (∃ i, actual i < 0) ∧ Tendsto (fun i => actual i / inertia i) F atBot := by
  have h := (gaussian_negative_from_bracket hA hgram hadverse).2
  exact ⟨exists_negative_of_trial h upper limit,
    quotient_tendsto_atBot h upper limit positive massLimit⟩

end PlasmaLean.Stability.SheetPacketEnergy
