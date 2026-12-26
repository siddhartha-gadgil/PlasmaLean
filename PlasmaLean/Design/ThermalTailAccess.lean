/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.FullOrbitPulse
import Mathlib.Tactic

/-! # Relativistic access to an initially empty region

The mass shell, a bounded impulse, and the finite vertical extent of the
plasma give support tests on full-particle trajectories. The magnetic-only
estimate controls turning in an arbitrary three-dimensional field. -/

public section
noncomputable section
namespace PlasmaLean.Design.ThermalTailAccess

open Set MeasureTheory
open scoped InnerProductSpace

/-- The impulse and rest momentum cost of sending a particle through a
distance `d` in time `h`. Here `W` is its relativistic momentum denominator
at a tested time and `L` its momentum component towards the target. -/
theorem longitudinal_speed {d c h σ F M P W L : ℝ}
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hh : 0 < h) (hW : 0 < W)
    (den : W ≤ P + F * h + M) (front : σ * P - F * h ≤ L)
    (budget : F * h * (c * h + d) + d * M < P * (c * h * σ - d)) :
    d / h < c * L / W := by
  apply (lt_div_iff₀ hW).mpr
  apply (lt_of_mul_lt_mul_right (a := h) _ hh.le)
  have h₁ := mul_le_mul_of_nonneg_left den hd
  have h₂ := mul_le_mul_of_nonneg_left front (mul_nonneg hc hh.le)
  field_simp
  nlinarith only [h₁, h₂, budget]

/-- For each strict light-travel budget and a sufficiently aligned cone,
a finite nonempty momentum interval lies above the impulse threshold. -/
theorem momentum_band_exists {c h σ d K : ℝ} (light : d < c * h * σ) :
    ∃ P : ℝ, 0 < P ∧ ∀ p ∈ Icc P (P + 1), K < p * (c * h * σ - d) := by
  let g := c * h * σ - d
  have hg : 0 < g := sub_pos.mpr light
  refine ⟨max 0 (K / g) + 1, by positivity, ?_⟩
  intro p hp
  apply (div_lt_iff₀ hg).mp
  have := le_max_right 0 (K / g)
  linarith only [this, hp.1]

/-- Any differentiable flight whose projected velocity stays above the
required mean velocity passes the supporting plane by the test time. -/
theorem passes_supporting_plane {z w : ℝ → ℝ} {d h : ℝ} (hh : 0 < h)
    (cont : ContinuousOn z (Icc 0 h))
    (path : ∀ t ∈ Ioo 0 h, HasDerivAt z (w t) t)
    (speed : ∀ t ∈ Ioo 0 h, d / h < w t) : d < z h - z 0 := by
  obtain ⟨t, ht, slope⟩ := exists_hasDerivAt_eq_slope z w hh cont path
  have hs := speed t ht
  rw [slope, sub_zero] at hs
  exact (div_lt_div_iff_of_pos_right hh).mp hs

/-- Integrating the bounded angular speed before contact propagates the
birth cone even in a spatially varying three-dimensional magnetic field. -/
theorem turn_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u du : ℝ → E} {n : E} {α ω t : ℝ} (ht : 0 ≤ t) (birth : ‖u 0 - n‖ ≤ α)
    (path : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (du s) (Icc 0 t) s)
    (angular : ∀ s ∈ Icc 0 t, ‖du s‖ ≤ ω) : ‖u t - n‖ ≤ α + ω * t := by
  have mv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le path angular
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at mv
  have triangle := norm_sub_le_norm_sub_add_norm_sub (u t) (u 0) n
  linarith only [triangle, mv, birth]

/-- The chord of the unit sphere controls the projection of the actual
velocity direction on the chosen vertical normal. -/
theorem direction_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u n : E} {b : ℝ} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (cap : ‖u - n‖ ≤ b) :
    1 - b ^ 2 / 2 ≤ ⟪u, n⟫_ℝ := by
  have sq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans cap)).mpr cap
  rw [norm_sub_sq_real, hu, hn] at sq
  linarith

/-- A lower bound for projected flight when the angular chord can grow
at rate `ω`. The result uses only the position derivative, and allows
piecewise continuous fields along the path. -/
theorem projected_flight {z w : ℝ → ℝ} {h v α ω : ℝ} (hh : 0 ≤ h)
    (cont : ContinuousOn z (Icc 0 h))
    (path : ∀ t ∈ Ioo 0 h, HasDerivAt z (w t) t)
    (projected : ∀ t ∈ Ioo 0 h, v * (1 - (α + ω * t) ^ 2 / 2) ≤ w t) :
    v * ((1 - α ^ 2 / 2) * h - α * ω / 2 * h ^ 2 - ω ^ 2 / 6 * h ^ 3) ≤
      z h - z 0 := by
  let g := fun t : ℝ =>
    v * ((1 - α ^ 2 / 2) * t - α * ω / 2 * t ^ 2 - ω ^ 2 / 6 * t ^ 3)
  have dg (t : ℝ) : HasDerivAt g (v * (1 - (α + ω * t) ^ 2 / 2)) t := by
    have hd := ((((hasDerivAt_id' t).const_mul (1 - α ^ 2 / 2)).sub
      ((hasDerivAt_pow 2 t).const_mul (α * ω / 2))).sub
      ((hasDerivAt_pow 3 t).const_mul (ω ^ 2 / 6))).const_mul v
    convert hd using 1
    ring
  have mono : MonotoneOn (fun t => z t - g t) (Icc 0 h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h)
      (f' := fun t => w t - v * (1 - (α + ω * t) ^ 2 / 2))
      (cont.sub (fun t ht => (dg t).continuousAt.continuousWithinAt))
    · intro t ht
      rw [interior_Icc] at ht
      exact ((path t ht).sub (dg t)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (projected t ht)
  have H := mono (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  simp only [g, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    sub_zero] at H
  linarith

/-- The 4 m magnetic rigidity band for a singly charged triton implies
dimensionless momentum greater than 2.1. Mass and charge are in SI units. -/
theorem triton_momentum {p m q c : ℝ} (charge : 1.60e-19 ≤ q)
    (mass : m ≤ 5.02e-27) (light : 0 ≤ c) (lightCap : c ≤ 3e8)
    (band : 4 * q * 5.12 ≤ p) : 2.1 * (m * c) ≤ p := by
  have mc := mul_le_mul mass lightCap light (by norm_num)
  linarith only [mc, charge, band]

/-- On this finite momentum band the exact triton mass shell puts the
speed above 269 million metres per second. -/
theorem triton_speed {v c x : ℝ} (px : 2.1 ≤ x) (hc : 2.99e8 ≤ c)
    (hv : 0 ≤ v) (shell : v ^ 2 * (1 + x ^ 2) = x ^ 2 * c ^ 2) :
    2.69e8 ≤ v := by
  by_contra! low
  have v2 := (sq_lt_sq₀ hv (by norm_num : 0 ≤ (2.69e8 : ℝ))).mpr low
  have x2 := (sq_le_sq₀ (by norm_num : 0 ≤ (2.1 : ℝ)) (by linarith)).mpr px
  have c2 := (sq_le_sq₀ (by norm_num : 0 ≤ (2.99e8 : ℝ)) (by linarith)).mpr hc
  have prod := mul_le_mul x2 (show (2.99e8 : ℝ)^2 - (2.69e8 : ℝ)^2 ≤ c^2 - v^2 by linarith)
    (by norm_num) (sq_nonneg x)
  nlinarith only [prod, shell, v2]

/-- In the velocity cap and magnetic rigidity band, 14 ns suffice to
leave the 2.801 m upper half-slab from a nonnegative starting height. -/
theorem shaped_slab_exit {v z₀ z₁ : ℝ} (speed : 2.69e8 ≤ v) (side : 0 ≤ z₀)
    (flight : v * ((1 - 0.1 ^ 2 / 2) * 14e-9 - 0.1 * 7.5e7 / 2 * (14e-9) ^ 2 -
      (7.5e7) ^ 2 / 6 * (14e-9) ^ 3) ≤ z₁ - z₀) : 2.801 < z₁ := by
  linarith only [speed, side, flight]

/-- A magnetic trajectory in the selected birth cone cannot stay in the
shaped hot core through 14 ns. The direction is chosen towards the nearer
supporting plane. No field-line surface equation enters this flight test. -/
theorem shaped_flight_from_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : E} {u : ℝ → E} {z : ℝ → ℝ} {v : ℝ} (hn : ‖n‖ = 1)
    (speed : 2.69e8 ≤ v) (side : 0 ≤ z 0) (cont : ContinuousOn z (Icc 0 14e-9))
    (path : ∀ t ∈ Ioo 0 14e-9, HasDerivAt z (v * ⟪u t, n⟫_ℝ) t)
    (unit : ∀ t ∈ Ioo 0 14e-9, ‖u t‖ = 1)
    (turn : ∀ t ∈ Ioo 0 14e-9, ‖u t - n‖ ≤ 0.1 + 7.5e7 * t) :
    2.801 < z 14e-9 := by
  refine shaped_slab_exit speed side (projected_flight (by norm_num) cont path ?_)
  intro t ht
  exact mul_le_mul_of_nonneg_left (direction_projection (unit t ht) hn (turn t ht)) (by linarith)

/-- Positive birth mass in a measurable event of crossing trajectories
gives strictly positive crossing mass. -/
theorem crossing_mass {X : Type*} [MeasurableSpace X] {μ : Measure X} {births hits : Set X}
    (positive : 0 < μ births) (event : births ⊆ hits) : 0 < μ hits :=
  positive.trans_le (measure_mono event)

/-- If each of a positive mass of paths spends an open interval in the
exterior, the covering by rational-time snapshots gives one common time
of strictly positive exterior population. Zero-mass grazings cannot
supply the conclusion. -/
theorem positive_snapshot {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {births : Set X} {snapshot : ι → Set X}
    (positive : 0 < μ births) (cover : births ⊆ ⋃ i, snapshot i) :
    ∃ i, 0 < μ (snapshot i) := by
  by_contra! h
  have zero : μ (⋃ i, snapshot i) = 0 := measure_iUnion_null fun i => le_antisymm (h i) bot_le
  have := crossing_mass positive cover
  simp only [zero, lt_self_iff_false] at this

/-- At distances beyond the causal horizon even the undeflected flight
cannot establish a crossing. -/
theorem short_pulse {travel c h d : ℝ} (causal : travel ≤ c * h) (short : c * h < d) :
    travel < d := causal.trans_lt short

end PlasmaLean.Design.ThermalTailAccess
