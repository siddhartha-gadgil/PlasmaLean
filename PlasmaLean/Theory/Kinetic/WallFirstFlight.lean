/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.PulseBudget
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# First arrival of a hot particle at a material wall

The time variable runs backward from incidence. Positive depth points inside the vessel.
A lower bound on normal acceleration controls the depth loss relative to straight transport.
For a flight with bounded removal rate, an incident power floor integrated over positive
times gives a cumulative material dose in joules per square metre. Converting incidence
to deposition requires a supplied material retention law.
-/

public section
noncomputable section
namespace PlasmaLean.Kinetic.WallFirstFlight

open Set MeasureTheory

/-- A one-sided Taylor bound on a closed flight interval. Only the interior needs
derivatives. The endpoint values of the normal velocity are supplied by continuity. -/
theorem depth_lower_of_acceleration {T A : ℝ} {depth velocity accel : ℝ → ℝ}
    (cd : ContinuousOn depth (Icc 0 T)) (cv : ContinuousOn velocity (Icc 0 T))
    (dd : ∀ s ∈ Ioo 0 T, HasDerivAt depth (velocity s) s)
    (dv : ∀ s ∈ Ioo 0 T, HasDerivAt velocity (accel s) s)
    (ha : ∀ s ∈ Ioo 0 T, -A ≤ accel s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    depth 0 + velocity 0 * t - A * t ^ 2 / 2 ≤ depth t := by
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have inner {x : ℝ} (hx : x ∈ interior (Icc 0 T)) : x ∈ Ioo 0 T := by
    simpa only [interior_Icc] using hx
  have lower (s : ℝ) (hs : s ∈ Icc 0 T) : velocity 0 - A * s ≤ velocity s := by
    have h := (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv cv
      (fun x hx => (dv x (inner hx)).differentiableAt.differentiableWithinAt)
      (C := -A) (fun x hx => by rw [(dv x (inner hx)).deriv]; exact ha x (inner hx))
      0 hz s hs hs.1
    linarith
  have mono : MonotoneOn (fun s => depth s - velocity 0 * s + A / 2 * s ^ 2) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun s => velocity s - velocity 0 + A * s)
      ((cd.sub (continuousOn_const.mul continuousOn_id)).add (by fun_prop)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs ⊢
      have h := ((dd s hs).sub ((hasDerivAt_id' s).const_mul (velocity 0))).add
        ((hasDerivAt_pow 2 s).const_mul (A / 2))
      convert h.hasDerivWithinAt using 1
      ring
    · intro s hs
      linarith only [lower s (interior_subset hs)]
  have h := mono hz ht ht.1
  dsimp at h
  linarith

/-- A backward flight with zero depth at incidence lies strictly inside at each
positive time before twice its initial inward normal speed is lost to the acceleration bound. -/
theorem depth_pos_before_return {T A : ℝ} {depth velocity accel : ℝ → ℝ}
    (cd : ContinuousOn depth (Icc 0 T)) (cv : ContinuousOn velocity (Icc 0 T))
    (dd : ∀ s ∈ Ioo 0 T, HasDerivAt depth (velocity s) s)
    (dv : ∀ s ∈ Ioo 0 T, HasDerivAt velocity (accel s) s)
    (ha : ∀ s ∈ Ioo 0 T, -A ≤ accel s) (wall : depth 0 = 0)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (flight : A * t < 2 * velocity 0) : 0 < depth t := by
  have h := depth_lower_of_acceleration cd cv dd dv ha (Ioc_subset_Icc_self ht)
  rw [wall] at h
  nlinarith only [h, mul_lt_mul_of_pos_right flight ht.1]

/-- Normalized energy-flux fraction of a Maxwellian in an energy band. The variable is
kinetic energy divided by temperature energy. -/
theorem maxwellian_band_integral (lo hi : ℝ) :
    (∫ x in lo..hi, x ^ 2 * Real.exp (-x) / 2) =
      Real.exp (-lo) * (1 + lo + lo ^ 2 / 2) -
        Real.exp (-hi) * (1 + hi + hi ^ 2 / 2) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => -(Real.exp (-x) * (1 + x + x ^ 2 / 2)))
    (f' := fun x => x ^ 2 * Real.exp (-x) / 2) (a := lo) (b := hi) (fun x _ => by
      have dp := ((hasDerivAt_id' x).const_add 1).add ((hasDerivAt_pow 2 x).div_const 2)
      convert (((hasDerivAt_id' x).neg.exp.mul dp).neg) using 1
      simp [Pi.add_apply, Pi.neg_apply]
      ring)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  linarith only [h]

/-- Integrate a first-impact power floor under constant-rate attenuation. Rates at the
single launch and terminal times do not enter the cumulative dose. Zero removal gives
the unattenuated rectangular dose. -/
theorem dose_lower_of_attenuated_power {T t C ν : ℝ} (deposited : Contract.PulseRate T)
    (ht : t ∈ Icc 0 T)
    (floor : ∀ s ∈ Ioo 0 t, C * Real.exp (-ν * s) ≤ deposited.rate s) :
    C * (if ν = 0 then t else (1 - Real.exp (-ν * t)) / ν) ≤ deposited.total t := by
  have hi : IntervalIntegrable (fun s : ℝ => C * Real.exp (-ν * s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have bound := intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hi
    (deposited.intervalIntegrable_prefix ht) floor
  rw [intervalIntegral.integral_const_mul] at bound
  by_cases hn : ν = 0
  · simpa [hn, Contract.PulseRate.total] using bound
  · simp only [hn, ↓reduceIte]
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hn),
      integral_exp] at bound
    simp only [mul_zero, Real.exp_zero, smul_eq_mul, inv_neg] at bound
    calc
      C * ((1 - Real.exp (-ν * t)) / ν) = C * (-ν⁻¹ * (Real.exp (-ν * t) - 1)) := by ring
      _ ≤ _ := by simpa only [Contract.PulseRate.total] using bound

/-- Reject a predeclared cumulative wall-dose cap when the attenuated first arrivals
already exceed it on a single prefix of the pulse. -/
theorem not_dose_cap {T t C ν cap : ℝ} (deposited : Contract.PulseRate T)
    (ht : t ∈ Icc 0 T)
    (floor : ∀ s ∈ Ioo 0 t, C * Real.exp (-ν * s) ≤ deposited.rate s)
    (insufficient : cap < C * (if ν = 0 then t else (1 - Real.exp (-ν * t)) / ν)) :
    ¬ deposited.total t ≤ cap :=
  not_le_of_gt (lt_of_lt_of_le insufficient (dose_lower_of_attenuated_power deposited ht floor))

end PlasmaLean.Kinetic.WallFirstFlight
