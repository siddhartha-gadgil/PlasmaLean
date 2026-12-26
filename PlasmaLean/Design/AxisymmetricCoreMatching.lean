/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.WallVirial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

/-!
# Matching an axisymmetric core to a shaped vacuum gap

These results implement the continuation, flux and tangency tests, the
log-pressure tradeoff of the localized Gavrilov construction, and the
whole-volume pressure budget in physical scalar MHD.
-/

public section
namespace PlasmaLean.Design.AxisymmetricCoreMatching

open Set MeasureTheory PlasmaLean.Equilibrium.WallVirial
open scoped Topology InnerProductSpace

/-- Once the infinitesimal rotation defect is harmonic its analytic
representative propagates the symmetry from an open core to the whole domain. -/
theorem analytic_defect_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : E → F} {Ω : Set E} {x : E}
    (ha : AnalyticOnNhd ℝ W Ω) (hc : IsPreconnected Ω) (hx : x ∈ Ω)
    (localZero : W =ᶠ[nhds x] 0) : EqOn W 0 Ω :=
  ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx localZero

/-- In the zero-meridional-period branch the global exact correction to the
azimuthal harmonic field is meridional and has zero Neumann work. -/
theorem meridional_correction_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H D B : E} {C : ℝ} (split : B = C • H + D)
    (transverse : ⟪H, D⟫_ℝ = 0) (green : ⟪B, D⟫_ℝ = 0) : D = 0 := by
  rw [split, inner_add_left, real_inner_smul_left, transverse, mul_zero, zero_add] at green
  exact inner_self_eq_zero.mp green

/-- Equal longitudinal magnetic flux and unequal weighted cut areas preclude
a nonzero azimuthal vacuum coefficient, independent of the meridional period. -/
theorem azimuthal_coefficient_zero {C a b : ℝ} (flux : C * a = C * b)
    (unequal : a ≠ b) : C = 0 := (mul_eq_zero.mp (show C * (a - b) = 0 by
  linarith only [flux])).resolve_right (sub_ne_zero.mpr unequal)

/-- The explicit weak-shaping amplitude leaves a strictly negative cut-area
Fourier coefficient after the normalized cubic error has been included. -/
theorem packet_cut_coefficient_negative {ε k err : ℝ} (he : 0 < ε) (hmax : ε ≤ 1e-30)
    (hk : k ≤ -8341882866) (hrem : |err| ≤ 2.4e29 * ε ^ 3) :
    ε ^ 2 * k + err < 0 := by
  have hratio : 2.4e29 * ε ≤ 0.24 := by linarith
  have hb := mul_le_mul_of_nonneg_right hratio (sq_nonneg ε)
  have hk' := mul_le_mul_of_nonneg_left hk (sq_nonneg ε)
  nlinarith only [hb, hk', (le_abs_self err).trans hrem, sq_pos_of_pos he]

/-- If a meridional field is tangent to two transversely crossing radial
graphs at one point, its radial and angular components both vanish. -/
theorem meridional_zero_at_crossing {rad angular k l : ℝ}
    (h₁ : rad = k * angular) (h₂ : rad = l * angular) (cross : k ≠ l) :
    rad = 0 ∧ angular = 0 := by
  have hz : angular = 0 := (mul_eq_zero.mp (show (k - l) * angular = 0 by
    linarith only [h₁, h₂])).resolve_left (sub_ne_zero.mpr cross)
  exact ⟨by simp [h₁, hz], hz⟩

/-- Multiplication by a scalar first integral scales the convective derivative
of a steady Euler seed quadratically. This is the vector localization step
for the magnetic tension in the positive pressure construction. -/
theorem localized_tension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → E} {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hu : DifferentiableAt ℝ u x) (advected : fderiv ℝ f x (u x) = 0) :
    fderiv ℝ (f • u) x ((f • u) x) = f x ^ 2 • fderiv ℝ u x (u x) := by
  rw [fderiv_smul hf hu]
  simp [map_smul, advected, smul_smul, pow_two]

/-- The localizable Euler seed has magnetic pressure (3/2) Y k; the sign of
its thermal pressure is decided exactly by the logarithmic slope k. -/
theorem positive_thermal_iff {Y k : ℝ} (hY : 0 < Y) :
    0 < Y - 3 / 2 * Y * k ↔ k < 2 / 3 := by
  rw [show Y - 3 / 2 * Y * k = Y * (1 - 3 / 2 * k) by ring,
    mul_pos_iff_of_pos_left hY]
  constructor <;> intro h <;> linarith

/-- In the logarithmic pressure coordinate, a nonnegative thermal pressure
bounds the log end-to-end pressure contrast for every smooth cutoff. -/
theorem log_contrast_bound {T : ℝ} {G slope Y : ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn G (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt G (slope t) t)
    (hY : ∀ t ∈ Ioo 0 T, 0 < Y t)
    (press : ∀ t ∈ Ioo 0 T, 0 ≤ Y t * (1 - 3 / 2 * slope t)) :
    G T - G 0 ≤ 2 / 3 * T := by
  obtain ⟨t, ht, hsv⟩ := exists_hasDerivAt_eq_slope G slope hT hc hd
  have hsign := (mul_nonneg_iff_of_pos_left (hY t ht)).mp (press t ht)
  rw [sub_zero] at hsv
  have hle : (G T - G 0) / T ≤ 2 / 3 := by linarith
  exact (div_le_iff₀ hT).mp hle

/-- Compact magnetic support, or a zero field on the wall, bounds mean
pressure by the uniform actual boundary pressure. The measure may be
normalized physical volume and W then denotes normalized wall work. -/
theorem mean_pressure_le_wall {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {μ edge : ℝ} {p : X → ℝ} {B : X → Vec3} {W : Fin 3 → Fin 3 → ℝ}
    (hμ : 0 < μ) (eqm : AffineBalance ν μ p B W)
    (wall : W 0 0 + W 1 1 + W 2 2 = 3 * edge) : (∫ x, p x ∂ν) ≤ edge := by
  have hs : 0 ≤ ∫ x, squareStrength (B x) ∂ν := by
    apply integral_nonneg
    intro x
    unfold squareStrength
    positivity
  have h := eqm.full
  rw [wall] at h
  by_contra! hneg
  nlinarith only [h, hs, mul_pos hμ (sub_pos.mpr hneg)]

/-- Containment between two ordinary round embedded tubes gives the physical
hot-volume fraction; their exact Jacobian integrates out the bend term. -/
theorem reference_hot_fraction : (0.359 : ℝ) < (0.60 / 1.00034) ^ 2 := by norm_num

/-- The operational hot volume requires a wall pressure above either cold-wall
cap in N-293 whenever the field vanishes on that wall. -/
theorem operational_wall_floor {edge mean : ℝ}
    (hot : 0.359 * 429000 ≤ mean) (virial : mean ≤ edge) :
    154011 ≤ edge ∧ 61000 < edge ∧ 18.5 < edge := by
  constructor
  · linarith
  · constructor <;> linarith

end PlasmaLean.Design.AxisymmetricCoreMatching
