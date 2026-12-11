/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.WallRotationOrbits
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic

/-!
# A second boundary compatibility for a repaired two-lobe launch

At zero normal grazing acceleration the free time derivative drops out.
An occupied energy interval and an analytic prescribed wall trace continue
the remaining condition to the direction of the guide. A logarithmic bound
on the lobe's second pitch coefficient propagates its angular holes along
a complete material curve.
-/

public section
noncomputable section

namespace PlasmaLean.Design.ResonantGrazingLaunch

open Set Filter
open scoped Topology

/-- Combine the constant and linear pitch coefficients of the first normal
jet with its differentiated transport equation. The derivative of the
second pitch datum enters with exactly three times the normal acceleration.
Here the Codazzi and solenoidal relations have supplied `ya` and `za`. -/
theorem second_boundary_compatibility
    {a k xa ya za c dc ell normalB h₂ dh₂ xh yh zh h₁ dh₀ : ℝ}
    (oddJet : h₁ = -dh₂ + xh / 2)
    (evenJet : dh₀ = -2 * xa * h₂ - 2 * a * dh₂ - dc * zh + c * yh)
    (differentiated : dh₀ + a * h₁ - k * xh - ell * yh - normalB * zh = 0)
    (angular : c - ell = -za) (transverse : -dc - normalB = ya) :
    3 * a * dh₂ + 2 * xa * h₂ = (a / 2 - k) * xh - za * yh + ya * zh := by
  rw [oddJet, evenJet] at differentiated
  linear_combination -differentiated + yh * angular + zh * transverse

/-- At resonance the future time slope is immaterial. The remaining
condition is linear in inverse rigidity, with coefficients from the
actual launch and its prescribed field. Multiplication clears its only
denominator, leaving an analytic function on all directions. -/
theorem eliminate_rigidity {k b g xk xb zk zb yk yb h₂ xh yh zh : ℝ}
    (resonance : k + g * b = 0)
    (launch : 2 * (xk + g * xb) * h₂ + k * xh +
      (zk + g * zb) * yh - (yk + g * yb) * zh = 0) :
    2 * (b * xk - k * xb) * h₂ + b * k * xh +
      (b * zk - k * zb) * yh - (b * yk - k * yb) * zh = 0 := by
  linear_combination b * launch - (2 * xb * h₂ + zb * yh - yb * zh) * resonance

/-- Identity continuation on the connected Euclidean covering of the unit
tangent bundle. The cover supplied by the wall chart and the nonzero guide
uses two spatial angles and one angular direction. -/
theorem continue_resonance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {z₀ : E} (analytic : AnalyticOnNhd ℝ f univ) (patch : f =ᶠ[𝓝 z₀] 0) :
    f = 0 := by
  funext x
  exact analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z₀) patch (mem_univ x)

/-- At an aligned tangent direction `b = 0`, the angular derivative of
the magnetic normal acceleration is minus the guide strength. The
remaining identity is an ordinary directional equation along the material. -/
theorem guide_direction {k xb strength yb h₂ yh zh : ℝ} (curved : k ≠ 0)
    (launch : 2 * (-k * xb) * h₂ + k * strength * yh + k * yb * zh = 0) :
    strength * yh + yb * zh = 2 * xb * h₂ := by
  apply (mul_left_cancel₀ curved)
  linear_combination launch

/-- The exact squared-pitch derivative of a cleared repaired lobe. Here
`z` is its unnormalized tangent projection and `s` the axis norm squared.
No normalized axis is needed at its zeros. -/
theorem lobe_pitch_jet (L : ℕ) (s z C : ℝ) :
    HasDerivAt (fun t : ℝ => z ^ (2 * L) * (1 - t) ^ L *
        (s + C * (s - (1 - t) * z ^ 2)))
      (-(L : ℝ) * (z ^ (2 * L) * (s + C * (s - z ^ 2))) +
        C * z ^ (2 * L) * z ^ 2) 0 := by
  have ht := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))
  have inside := (hasDerivAt_const (0 : ℝ) s).sub (ht.mul_const (z ^ 2))
  apply ((((ht.pow L).const_mul (z ^ (2 * L))).mul ((inside.const_mul C).const_add s))).congr_deriv
  simp
  ring

/-- The second pitch coefficient is bounded relative to the lobe itself
even at its exact angular zeros. The physical normalized weights and
positive sums preserve the same bound. -/
theorem lobe_relative_bound {s z C : ℝ} (L : ℕ) (cap : z ^ 2 ≤ s) (hc : 0 ≤ C) :
    let F := z ^ (2 * L) * (s + C * (s - z ^ 2))
    |-(L : ℝ) * F + C * z ^ (2 * L) * z ^ 2| ≤ ((L : ℝ) + C) * F := by
  intro F
  have power : 0 ≤ z ^ (2 * L) := by rw [pow_mul]; positivity
  have weight : z ^ (2 * L) * z ^ 2 ≤ F := by
    dsimp [F]
    apply mul_le_mul_of_nonneg_left _ power
    linarith only [cap, mul_nonneg hc (sub_nonneg.mpr cap)]
  have nonneg := (mul_nonneg power (sq_nonneg z)).trans weight
  have Cweight := mul_le_mul_of_nonneg_left weight hc
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg hc nonneg, mul_nonneg hc (mul_nonneg power (sq_nonneg z))]
  · nlinarith only [Cweight, mul_nonneg (L.cast_nonneg (α := ℝ)) nonneg]

/-- In the actual N369 numerator a positive-degree lobe vanishes precisely
when the physical momentum is perpendicular to its unnormalized axis. -/
theorem native_lobe_zero {L : ℕ} (degree : 0 < L) (w ω : Fields.Space) (unit : ‖ω‖ = 1) :
    WallRotationOrbits.repairedTerm L w ω = 0 ↔ inner ℝ ω w = 0 := by
  let z := inner ℝ ω w
  have cap := abs_real_inner_le_norm ω w
  rw [unit, one_mul] at cap
  have sq := pow_le_pow_left₀ (abs_nonneg _) cap 2
  rw [sq_abs] at sq
  change z ^ (2 * L) * (‖w‖ ^ 2 + L * (2 * L + 3 : ℝ) * (‖w‖ ^ 2 - z ^ 2)) = 0 ↔ z = 0
  constructor
  · intro hz
    by_contra hn
    have pos : 0 < z ^ 2 := sq_pos_of_ne_zero hn
    have nz : 0 < ‖w‖ ^ 2 := lt_of_lt_of_le pos sq
    have t : 0 ≤ (L : ℝ) * (2 * L + 3 : ℝ) * (‖w‖ ^ 2 - z ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr sq)
    exact (mul_ne_zero (pow_ne_zero _ hn) (ne_of_gt (add_pos_of_pos_of_nonneg nz t))) hz
  · rintro hz
    rw [hz, zero_pow (by omega : 2 * L ≠ 0), zero_mul]

/-- A propagated angular zero on a complete compact-wall tangent trajectory
is incompatible with its tangent always following one fixed laboratory line.
The proof uses Grönwall on the physical trace and the mean value theorem
on the actual bounded projection of the spatial trajectory. -/
theorem no_compact_zero_orbit (f df p dp : ℝ → ℝ) {K R : ℝ}
    (fd : ∀ t, HasDerivAt f (df t) t) (pd : ∀ t, HasDerivAt p (dp t) t)
    (zero : f 0 = 0) (bound : ∀ t, 0 ≤ t → |df t| ≤ K * |f t|)
    (direction : ∀ t, 0 ≤ t → f t = 0 → |dp t| = 1)
    (compact : ∀ t, 0 ≤ t → |p t| ≤ R) : False := by
  have rpos := (abs_nonneg (p 0)).trans (compact 0 le_rfl)
  let T := 2 * R + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have vanish := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (a := (0 : ℝ)) (b := T) (K := K)
    (continuous_iff_continuousAt.mpr fun x => (fd x).continuousAt).continuousOn
    (fun x _ => (fd x).hasDerivWithinAt) zero (fun x hx => bound x hx.1)
  obtain ⟨t, ht, hv⟩ := exists_hasDerivAt_eq_slope p dp hT
    (continuous_iff_continuousAt.mpr fun x => (pd x).continuousAt).continuousOn
    (fun x _ => pd x)
  have unit := direction t ht.1.le (vanish t ⟨ht.1.le, ht.2.le⟩)
  rw [hv, sub_zero, abs_div, abs_of_pos hT] at unit
  have span := (div_eq_iff hT.ne').mp unit
  have lim := (abs_sub (p T) (p 0)).trans (add_le_add (compact T hT.le) (compact 0 le_rfl))
  dsimp [T] at span
  linarith only [span, lim]

end PlasmaLean.Design.ResonantGrazingLaunch
