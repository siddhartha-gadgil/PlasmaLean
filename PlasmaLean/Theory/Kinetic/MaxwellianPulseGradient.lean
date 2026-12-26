/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.FullOrbit
public import PlasmaLean.Theory.Kinetic.ApproximateInvariant
public import PlasmaLean.Theory.Fields.FieldDerivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Temperature gradients of drifting local Maxwellians on a pulse

Differentiate a positive Maxwellian along a characteristic. Along a line in
velocity space the cubic coefficient measures the spatial gradient of thermal
speed. Four velocities suffice even in the presence of quadratic forcing.
-/
public section
noncomputable section
namespace PlasmaLean.Kinetic
open PlasmaLean.Fields
open scoped RealInnerProductSpace

/-- Derivative of the actual Maxwellian along one characteristic. The three
functions are the log prefactor, thermal speed and velocity relative to the flow. -/
theorem maxwellianPulse_hasDerivAt {t A' h' : ℝ} {A h : ℝ → ℝ} {w : ℝ → Space}
    {w' : Space} (hA : HasDerivAt A A' t) (hh : HasDerivAt h h' t)
    (hw : HasDerivAt w w' t) (hpos : 0 < h t) :
    HasDerivAt (fun s => Real.exp (A s - ⟪w s, w s⟫ / (2 * h s ^ 2)))
      (Real.exp (A t - ⟪w t, w t⟫ / (2 * h t ^ 2)) *
        (A' - ⟪w t, w'⟫ / h t ^ 2 + ⟪w t, w t⟫ * h' / h t ^ 3)) t := by
  apply HasDerivAt.exp
  have hden : 2 * h t ^ 2 ≠ 0 := by positivity
  convert hA.sub ((hw.inner ℝ hw).div ((hh.pow 2).const_mul 2) hden) using 1
  rw [real_inner_comm w' (w t)]
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Temperature in energy units gives the one-coordinate thermal speed. -/
theorem maxwellianPulse_thermalSpeed_hasDerivAt {Θ : ℝ → ℝ} {x dΘ m : ℝ}
    (hΘ : HasDerivAt Θ dΘ x) (hm : 0 < m) (hpos : 0 < Θ x) :
    HasDerivAt (fun s => Real.sqrt (Θ s / m))
      (dΘ / (2 * m * Real.sqrt (Θ x / m))) x := by
  have hp : 0 < Θ x / m := div_pos hpos hm
  convert (hΘ.div_const m).sqrt hp.ne' using 1
  ring

/-- On the sampled velocity line the Lorentz acceleration along e is constant.
Only the spatial derivative of the bulk flow contributes the z-dependent
part of the relative acceleration projected onto e. -/
theorem maxwellianPulse_lorentz_projection (κ z : ℝ) (e u E B U V : Space) :
    ⟪e, κ • (E + cross (u + z • e) B) - (U + z • V)⟫ =
      ⟪e, κ • (E + cross u B) - U⟫ - z * ⟪e, V⟫ := by
  have hc : cross (u + z • e) B = cross u B + z • cross e B := by
    change (crossBilinear.flip B) (u + z • e) =
      (crossBilinear.flip B) u + z • (crossBilinear.flip B) e
    rw [map_add, map_smul]
  simp only [hc, inner_sub_right, real_inner_smul_right, inner_add_right, inner_cross_self]
  ring

/-- At the event and on the line v = u + z e, scalar material derivatives are
affine in z. Relative acceleration is projected onto the unit vector e. -/
structure MaxwellianPulseJet where
  logAmplitudeMaterial : ℝ
  logAmplitudeDirection : ℝ
  accelerationMaterial : ℝ
  accelerationDirection : ℝ
  thermalSpeedMaterial : ℝ
  thermalSpeedDirection : ℝ

/-- The normalized transport residual LM/M from the directional derivative formula. -/
@[expose] def MaxwellianPulseJet.residual (j : MaxwellianPulseJet) (h z : ℝ) : ℝ :=
  j.logAmplitudeMaterial + z * j.logAmplitudeDirection -
    z * (j.accelerationMaterial + z * j.accelerationDirection) / h ^ 2 +
    z ^ 2 * (j.thermalSpeedMaterial + z * j.thermalSpeedDirection) / h ^ 3

/-- The measured derivative equals the Maxwellian value times the modeled
residual when the local characteristic derivatives realize the event data. -/
theorem MaxwellianPulseJet.hasDerivAt_sample (j : MaxwellianPulseJet)
    {t z : ℝ} {A h : ℝ → ℝ} {w : ℝ → Space} {e w' : Space}
    (he : ⟪e, e⟫ = 1) (hwz : w t = z • e) (hh : 0 < h t)
    (hA : HasDerivAt A (j.logAmplitudeMaterial + z * j.logAmplitudeDirection) t)
    (hthermal : HasDerivAt h (j.thermalSpeedMaterial + z * j.thermalSpeedDirection) t)
    (hw : HasDerivAt w w' t)
    (hacc : ⟪e, w'⟫ = j.accelerationMaterial + z * j.accelerationDirection) :
    HasDerivAt (fun s => Real.exp (A s - ⟪w s, w s⟫ / (2 * h s ^ 2)))
      (Real.exp (A t - ⟪w t, w t⟫ / (2 * h t ^ 2)) * j.residual (h t) z) t := by
  convert maxwellianPulse_hasDerivAt hA hthermal hw hh using 1
  simp only [MaxwellianPulseJet.residual, hwz, real_inner_smul_left, real_inner_smul_right,
    he, hacc, mul_one, pow_two]

/-- Four velocity samples annihilate the constant, linear and quadratic terms. -/
@[expose] def maxwellianFourVelocity (R : ℝ → ℝ) (s : ℝ) : ℝ :=
  R (2 * s) - 2 * R s + 2 * R (-s) - R (-(2 * s))

/-- Exact coefficient recovery from a cubic on the velocity line. -/
theorem maxwellianFourVelocity_cubic (a b c d s : ℝ) :
    maxwellianFourVelocity (fun z => a + b * z + c * z ^ 2 + d * z ^ 3) s = 12 * s ^ 3 * d := by
  unfold maxwellianFourVelocity
  ring

/-- Uniform error in the four measured rates bounds their combination. -/
theorem maxwellianFourVelocity_bound {R : ℝ → ℝ} {s δ : ℝ}
    (hp : |R s| ≤ δ) (hn : |R (-s)| ≤ δ)
    (hpp : |R (2 * s)| ≤ δ) (hnn : |R (-(2 * s))| ≤ δ) :
    |maxwellianFourVelocity R s| ≤ 6 * δ := by
  unfold maxwellianFourVelocity
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp hp
  obtain ⟨hn₁, hn₂⟩ := abs_le.mp hn
  obtain ⟨hpp₁, hpp₂⟩ := abs_le.mp hpp
  obtain ⟨hnn₁, hnn₂⟩ := abs_le.mp hnn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A uniform four-sample error gives the sharp bound on the cubic coefficient
at any positive velocity spacing. -/
theorem maxwellianFourVelocity_cubic_bound {R : ℝ → ℝ} {a b c d s δ : ℝ}
    (hs : 0 < s) (hR : ∀ z, R z = a + b * z + c * z ^ 2 + d * z ^ 3)
    (hp : |R s| ≤ δ) (hn : |R (-s)| ≤ δ)
    (hpp : |R (2 * s)| ≤ δ) (hnn : |R (-(2 * s))| ≤ δ) : |d| ≤ δ / (2 * s ^ 3) := by
  have H := maxwellianFourVelocity_bound hp hn hpp hnn
  rw [funext hR, maxwellianFourVelocity_cubic, abs_mul,
    abs_of_pos (show 0 < 12 * s ^ 3 by positivity)] at H
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

/-- The cubic z³−3s²z alternates between ±2s³ at the four sample points. -/
theorem maxwellianFourVelocity_sharp (s : ℝ) :
    let R := fun z : ℝ => z ^ 3 - 3 * s ^ 2 * z
    R (2 * s) = 2 * s ^ 3 ∧ R s = -(2 * s ^ 3) ∧
      R (-s) = 2 * s ^ 3 ∧ R (-(2 * s)) = -(2 * s ^ 3) := by
  dsimp
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- A quadratic normalized source cancels. Sampling at one and two thermal
speeds recovers the directional derivative in inverse seconds. -/
theorem MaxwellianPulseJet.fourVelocity (j : MaxwellianPulseJet) {h : ℝ}
    (hh : 0 < h) (a b c : ℝ) :
    maxwellianFourVelocity (fun z => j.residual h z - (a + b * z + c * z ^ 2)) h =
      12 * j.thermalSpeedDirection := by
  unfold maxwellianFourVelocity MaxwellianPulseJet.residual
  field_simp
  ring

/-- A common pointwise error budget bounds the temperature gradient, irrespective
of any quadratic normalized forcing included in the four samples. -/
theorem MaxwellianPulseJet.thermalSpeed_gradient_bound (j : MaxwellianPulseJet)
    {h δ : ℝ} (hh : 0 < h) {R : ℝ → ℝ} {a b c : ℝ}
    (hR : ∀ z, R z = j.residual h z - (a + b * z + c * z ^ 2))
    (hp : |R h| ≤ δ) (hn : |R (-h)| ≤ δ)
    (hpp : |R (2 * h)| ≤ δ) (hnn : |R (-(2 * h))| ≤ δ) :
    2 * |j.thermalSpeedDirection| ≤ δ := by
  have H := maxwellianFourVelocity_bound hp hn hpp hnn
  rw [funext hR, j.fourVelocity hh, abs_mul] at H
  norm_num at H
  linarith

/-- Endpoint contrast on a profile parameterized by physical arclength. -/
theorem maxwellianPulse_profile_contrast {h d : ℝ → ℝ} {L δ : ℝ} (hL : 0 ≤ L)
    (hd : ∀ s ∈ Set.Icc 0 L, HasDerivAt h (d s) s)
    (hb : ∀ s ∈ Set.Icc 0 L, 2 * |d s| ≤ δ) : 2 * |h L - h 0| ≤ δ * L := by
  have hb' (s : ℝ) (hs : s ∈ Set.Icc 0 L) : |d s| ≤ δ / 2 := by linarith [hb s hs]
  have H := invariant_drift hd hb' (show L ∈ Set.Icc 0 L from ⟨hL, le_rfl⟩)
  linarith

/-- A zero residual throughout the segment forces identical endpoint thermal speeds. -/
theorem maxwellianPulse_profile_constant {h d : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ s ∈ Set.Icc 0 L, HasDerivAt h (d s) s)
    (hb : ∀ s ∈ Set.Icc 0 L, 2 * |d s| ≤ 0) : h L = h 0 := by
  have H := maxwellianPulse_profile_contrast hL hd hb
  apply sub_eq_zero.mp
  exact abs_nonpos_iff.mp (by linarith)

end PlasmaLean.Kinetic
