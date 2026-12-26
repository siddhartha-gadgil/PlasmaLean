/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ConservativeEdgeTrace
import Mathlib.Tactic

/-! # Transport of guarded thermal wall data on a finite collar

The signed-distance comparison gives two transverse legs for a nonthermal
specular contact. A single value on each extended trajectory defines the
initial and inner inflow data. The last inequalities price their net fluxes.
-/

public section
noncomputable section
namespace PlasmaLean.Design.TransportedThermalEdge

open Set MeasureTheory

/-- A positive normal launch and an acceleration bound control normal speed
through the whole proposed flight window. -/
theorem normal_speed {a K horizon : ℝ} (u du : ℝ → ℝ)
    (launch : a ≤ u 0) (bend : ∀ x ∈ Icc 0 horizon, HasDerivAt u (du x) x)
    (limit : ∀ x ∈ Ico 0 horizon, |du x| ≤ K) :
    ∀ x ∈ Icc 0 horizon, a - K * x ≤ u x := by
  intro x hx
  have bound := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (bend t ht).hasDerivWithinAt)
    (fun t ht => (show ‖du t‖ ≤ K from (limit t ht))) x hx
  rw [Real.norm_eq_abs, sub_zero] at bound
  linarith only [launch, (abs_le.mp bound).1]

/-- An explicit positive time reaching the inner surface, with no earlier
material revisit. The same result applies on the pre-impact leg in reverse. -/
theorem reaches_inner (z u : ℝ → ℝ) {a K d H : ℝ} (aPos : 0 < a) (depth : 0 < d)
    (bend : 0 ≤ K) (thin : 4 * K * d < a ^ 2) (horizon : a * H = 2 * d)
    (start : z 0 = 0) (smooth : ∀ x ∈ Icc 0 H, HasDerivAt z (u x) x)
    (speed : ∀ x ∈ Icc 0 H, a - K * x ≤ u x) :
    ∃ τ ∈ Ioc 0 H, z τ = d ∧ ∀ t ∈ Ioo 0 τ, 0 < z t ∧ z t < d := by
  have time : 0 < H := by
    by_contra! neg
    have m := mul_nonpos_of_nonneg_of_nonpos aPos.le neg
    linarith
  have boundK : K * H < a / 2 := by
    apply lt_of_mul_lt_mul_left (a := a) _ aPos.le
    nlinarith only [thin, congrArg (fun v : ℝ => K * v) horizon]
  have stable (t) (ht : t ∈ Icc 0 H) : a / 2 < u t := by
    linarith only [speed t ht, boundK, mul_le_mul_of_nonneg_left ht.2 bend]
  let pos := fun t => z t - (a / 2) * t
  have deriv (t) (ht : t ∈ Icc 0 H) : HasDerivAt pos (u t - a / 2) t := by
    convert (smooth t ht).sub ((hasDerivAt_id' t).const_mul (a / 2)) using 1
    simp
  have monotone : MonotoneOn pos (Icc 0 H) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 H)
      (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have inside := interior_subset ht
    rw [(deriv t inside).deriv]
    exact sub_nonneg.mpr (stable t inside).le
  have increasing : StrictMonoOn z (Icc 0 H) := by
    intro t ht s hs ts
    have cmp := monotone ht hs ts.le
    change z t - (a / 2) * t ≤ z s - (a / 2) * s at cmp
    linarith only [cmp, mul_lt_mul_of_pos_left ts (show 0 < a / 2 by positivity)]
  have first : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl, time.le⟩
  have last : H ∈ Icc 0 H := ⟨time.le, le_rfl⟩
  have terminal := monotone first last time.le
  change z 0 - (a / 2) * 0 ≤ z H - (a / 2) * H at terminal
  obtain ⟨τ, hτ, hit⟩ := intermediate_value_Icc time.le
    (fun t ht => (smooth t ht).continuousAt.continuousWithinAt)
    (show d ∈ Icc (z 0) (z H) from ⟨by linarith, by linarith⟩)
  have notZero : τ ≠ 0 := by rintro rfl; linarith
  refine ⟨τ, ⟨lt_of_le_of_ne hτ.1 (Ne.symm notZero), hτ.2⟩, hit, ?_⟩
  intro t ht
  have inside : t ∈ Icc 0 H := ⟨ht.1.le, ht.2.le.trans hτ.2⟩
  exact ⟨start ▸ increasing first inside ht.1, hit ▸ increasing inside hτ ht.2⟩

/-- The two directions at a specular contact give the same datum. If every
contact whose prescribed value differs from the background lies alone on
its inner-to-inner segment, the full prescribed wall history factors through
the transport trajectories. Unmarked contacts on each other segment agree. -/
theorem trace_factors {C S : Type*} (flight : C → S) (wall : C → ℝ) (thermal : S → ℝ)
    (isolated : ∀ x y, wall x ≠ thermal (flight x) → flight x = flight y → x = y) :
    Function.FactorsThrough wall flight := by
  intro x y same
  by_cases active : wall x = thermal (flight x)
  · by_cases other : wall y = thermal (flight y)
    · rw [active, other, same]
    · rw [isolated y x other same.symm]
  · rw [isolated x y active same]

/-- Existence of a trajectory assignment having the prescribed wall trace,
the background on unseen trajectories, positivity and the occupation bound.
Time and momentum may both be part of the trajectory label. -/
theorem extend_wall {C S : Type*} (flight : C → S) (wall : C → ℝ) (thermal : S → ℝ)
    (cap : ℝ) (wallRange : ∀ x, wall x ∈ Ioc 0 cap)
    (gasRange : ∀ s, thermal s ∈ Ioc 0 cap)
    (isolated : ∀ x y, wall x ≠ thermal (flight x) → flight x = flight y → x = y) :
    ∃ f : S → ℝ, (∀ x, f (flight x) = wall x) ∧ (∀ s, f s ∈ Ioc 0 cap) ∧
      ∀ s, (¬ ∃ x, flight x = s) → f s = thermal s := by
  classical
  have same := trace_factors flight wall thermal isolated
  refine ⟨Function.extend flight wall thermal, same.extend_apply thermal, ?_, ?_⟩
  · intro s
    by_cases visit : ∃ x, flight x = s
    · obtain ⟨x, rfl⟩ := visit
      rw [same.extend_apply thermal]
      exact wallRange x
    · rw [Function.extend_apply' wall thermal s visit]
      exact gasRange s
  · exact fun s h => Function.extend_apply' wall thermal s h

/-- Exact matched wall moments survive identifying the physical material
trace almost everywhere, including for angular observables. -/
theorem trace_readout {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f wall observable : X → ℝ) (trace : f =ᵐ[μ] wall) :
    (∫ x, observable x * f x ∂μ) = ∫ x, observable x * wall x ∂μ := by
  exact integral_congr_ae (trace.mono fun x hx => congrArg (fun v => observable x * v) hx)

/-- Integrate a pointwise flight-to-wall mismatch against any moment with
integrable compact support. In particular this controls the absolute local
signed flux on the inner cut without bounding either one-way flux. -/
theorem moment_error {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (actual reference size : X → ℝ) {d : ℝ}
    (ha : Integrable actual μ) (hr : Integrable reference μ) (hs : Integrable size μ)
    (closeness : ∀ᵐ x ∂μ, |actual x - reference x| ≤ d * size x) :
    |(∫ x, actual x ∂μ) - ∫ x, reference x ∂μ| ≤ d * ∫ x, size x ∂μ := by
  rw [← integral_sub ha hr, ← integral_const_mul]
  apply le_trans (abs_integral_le_integral_abs)
  exact integral_mono_ae (ha.sub hr).abs (hs.const_mul d) closeness

/-- Compact support, transversality and Lipschitz wall data produce an
explicit O(d) mismatch throughout each active leg, including its physical
inner boundary. The wall contact and nearest-point projection may differ. -/
theorem flight_error {d a c force Lt Ly Lp dist dt dp err : ℝ}
    (light : 0 ≤ c) (field : 0 ≤ force) (timeLip : 0 ≤ Lt)
    (spaceLip : 0 ≤ Ly) (momentumLip : 0 ≤ Lp) (age : dt ≤ 2 * d / a)
    (position : dist ≤ d + c * dt) (momentum : dp ≤ force * dt)
    (trace : err ≤ Lt * dt + Ly * dist + Lp * dp) :
    err ≤ d * (Ly + 2 * (Lt + c * Ly + force * Lp) / a) := by
  have coeff : 0 ≤ Lt + c * Ly + force * Lp := by positivity
  have past := mul_le_mul_of_nonneg_right age coeff
  linarith only [trace, past, mul_le_mul_of_nonneg_left position spaceLip,
    mul_le_mul_of_nonneg_left momentum momentumLip,
    show 2 * d / a * (Lt + c * Ly + force * Lp) = d * (2 * (Lt + c * Ly + force * Lp) / a)
      by ring]

/-- When the reference has a constant species stock per unit volume, every
prefix's signed net transfer equals the stock change, with a quadratic bound
in layer thickness. This quantity counts inflow and outflow with their signs. -/
theorem net_transfer {S₀ S₁ base transfer C d area : ℝ}
    (initial : |S₀ - base| ≤ C * d ^ 2 * area)
    (final : |S₁ - base| ≤ C * d ^ 2 * area) (ledger : transfer = S₁ - S₀) :
    |transfer| ≤ 2 * C * d ^ 2 * area := by
  rw [ledger]
  calc
    |S₁ - S₀| ≤ |S₁ - base| + |base - S₀| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm base S₀]; linarith

/-- Every fixed momentum guard and finite smooth tubular geometry admit a
strictly positive depth obeying the reach, arclength and acceleration caps. -/
theorem some_depth {a c K reach : ℝ} (guard : 0 < a) (light : 0 < c)
    (bend : 0 < K) (tube : 0 < reach) :
    ∃ d : ℝ, 0 < d ∧ d < reach / 4 ∧ d < a * reach / (8 * c) ∧ 4 * K * d < a ^ 2 := by
  let d := min (reach / 8) (min (a * reach / (16 * c)) (a ^ 2 / (8 * K)))
  have dp : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have t : d ≤ reach / 8 := min_le_left ..
  have speed : d ≤ a * reach / (16 * c) := (min_le_right ..).trans (min_le_left ..)
  have curv : d ≤ a ^ 2 / (8 * K) := (min_le_right ..).trans (min_le_right ..)
  have s := (le_div_iff₀ (by positivity : 0 < 16 * c)).mp speed
  have k := (le_div_iff₀ (by positivity : 0 < 8 * K)).mp curv
  refine ⟨d, dp, by linarith, (lt_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · linarith only [s, mul_pos dp light]
  · linarith only [k, mul_pos dp bend]

/-- Integration of the transport test derivative on the two physical legs.
The specular test has identical one-sided values at the material, leaving
only the two inner-cut terms. Flight parameter is physical time. -/
theorem weak_leg_pair {left right f : ℝ} (before after db da : ℝ → ℝ)
    (bd : ∀ t ∈ uIcc left 0, HasDerivAt before (db t) t)
    (ad : ∀ t ∈ uIcc 0 right, HasDerivAt after (da t) t)
    (bi : IntervalIntegrable db volume left 0) (ai : IntervalIntegrable da volume 0 right)
    (specularTest : before 0 = after 0) :
    (∫ t in left..0, f * db t) + (∫ t in (0 : ℝ)..right, f * da t) =
      f * (after right - before left) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt bd bi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt ad ai, specularTest]
  ring

end PlasmaLean.Design.TransportedThermalEdge
