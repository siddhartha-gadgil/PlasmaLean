/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic

/-!
# The pressure-driven current on a repeated cell

The physical reduction supplies a magnetic travel time and a coboundary on
the meridional section. The arithmetic uses full-device turns and the cell
count separately. A nonzero pressure slope need not obstruct rational rotation
unless a resonant travel-time coefficient is actually present.
-/

public section
noncomputable section
namespace PlasmaLean.Design.ResonantPressureCurrent

open Filter Set MeasureTheory
open scoped Topology

/-- An exact periodic orbit sums the one-cell current equation. -/
theorem closed_orbit_sum (Q : ℕ) (g source : ℕ → ℝ) {C : ℝ}
    (law : ∀ j < Q, g (j + 1) - g j = -C * source j) (closes : g Q = g 0) :
    C * ∑ j ∈ Finset.range Q, source j = 0 := by
  have h := Finset.sum_congr (s₁ := Finset.range Q) rfl
    (fun j hj => law j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub, closes, sub_self, ← Finset.mul_sum] at h
  linarith only [h]

/-- Orbit averaging keeps precisely the characters fixed under the cell
rotation amongst those whose Q-th power is one. -/
theorem cyclic_character (z : ℂ) (Q : ℕ) (root : z ^ Q = 1) :
    ∑ j ∈ Finset.range Q, z ^ j = if z = 1 then (Q : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have hsum := geom_sum_mul z Q
    rw [root, sub_self] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr h)

/-- Integrate the actual one-cell difference equation against a periodic
character. For the first mode use χ(u)=exp(−iu), with z=exp(iδ). -/
theorem section_coboundary {T δ : ℝ} {z : ℂ} (χ g forcing : ℝ → ℂ)
    (pc : Function.Periodic χ T) (pg : Function.Periodic g T)
    (cc : Continuous χ) (cg : Continuous g)
    (phase : ∀ x, χ x = z * χ (x + δ))
    (law : ∀ x, g (x + δ) - g x = forcing x) :
    (z - 1) * (∫ x in 0..T, χ x * g x) = ∫ x in 0..T, χ x * forcing x := by
  let h := fun x => χ x * g x
  have ph : Function.Periodic h T := fun x => by dsimp [h]; rw [pc x, pg x]
  have translate : (∫ x in 0..T, h (x + δ)) = ∫ x in 0..T, h x := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa [add_comm] using ph.intervalIntegral_add_eq δ 0
  have ht : (∫ x in 0..T, χ x * g (x + δ)) = z * ∫ x in 0..T, h x := by
    calc
      _ = ∫ x in 0..T, z * h (x + δ) := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [h]
        rw [← mul_assoc, ← phase]
      _ = _ := by rw [intervalIntegral.integral_const_mul, translate]
  have point (x : ℝ) : χ x * forcing x = χ x * g (x + δ) - χ x * g x := by
    rw [← law x, mul_sub]
  simp_rw [point]
  have cg' : Continuous (fun x => χ x * g (x + δ)) :=
    cc.mul (cg.comp (continuous_id.add continuous_const))
  have ccg : Continuous (fun x => χ x * g x) := cc.mul cg
  rw [intervalIntegral.integral_sub (μ := volume) (cg'.intervalIntegrable 0 T)
    (ccg.intervalIntegrable 0 T), ht]
  dsimp [h]
  ring

/-- Periodic integration by parts turns the negative derivative of the
magnetic travel time into the first-mode forcing −i times the roof integral. -/
theorem roof_derivative_mode {T : ℝ} (χ roof dRoof : ℝ → ℂ) (pc : Function.Periodic χ T)
    (pr : Function.Periodic roof T) (dc : ∀ x, HasDerivAt χ (-Complex.I * χ x) x)
    (dr : ∀ x, HasDerivAt roof (dRoof x) x) (hi : IntervalIntegrable dRoof volume 0 T) :
    (∫ x in 0..T, χ x * (-dRoof x)) = -Complex.I * (∫ x in 0..T, χ x * roof x) := by
  have cc : Continuous χ := continuous_iff_continuousAt.mpr fun x => (dc x).continuousAt
  have cr : Continuous roof := continuous_iff_continuousAt.mpr fun x => (dr x).continuousAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    cc.continuousOn cr.continuousOn (fun x _ => dc x) (fun x _ => dr x)
    ((continuous_const.mul cc).intervalIntegrable 0 T) hi
  have ep : χ T = χ 0 := by simpa using pc 0
  have er : roof T = roof 0 := by simpa using pr 0
  simp only [ep, er, sub_self, zero_sub, mul_assoc, intervalIntegral.integral_const_mul] at h
  simp only [mul_neg, intervalIntegral.integral_neg, h, neg_neg]

/-- Under the original repeat count, a nonzero exact resonance whose full
rotation lies between the two marked turns needs poloidal order over 1.43 billion. -/
theorem n220_resonant_order {N m n : ℕ} {ι : ℝ} (cells : 1013916310 ≤ N)
    (hn : 1 ≤ n) (upper : ι ≤ Real.sqrt 2 / 2)
    (resonant : (m : ℝ) * ι = (N : ℝ) * n) : 1430000000 < m := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have root : Real.sqrt 2 / 2 ≤ 0.708 := by nlinarith only [sq]
  have nn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have nN : (1013916310 : ℝ) ≤ N := by exact_mod_cast cells
  have big := mul_le_mul_of_nonneg_left nn (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have high := mul_le_mul_of_nonneg_left (upper.trans root) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  exact_mod_cast (by linarith only [nN, big, high, resonant] : (1430000000 : ℝ) < m)

/-- A nonzero magnetic-time Fourier component sets a lower price on the
normalized parallel current, with the true cell rotation angle 2πι/N. -/
theorem marked_mode_price {N ι : ℝ} (hN : 0 < N) (hi : 0 ≤ ι) (J Z roof : ℂ)
    (law : (Complex.exp (Complex.I * ((2 * Real.pi * ι / N : ℝ) : ℂ)) - 1) * (J - Z) =
      -Complex.I * roof) :
    N * ‖roof‖ ≤ 2 * Real.pi * ι * (‖J‖ + ‖Z‖) := by
  have normLaw := congrArg norm law
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul] at normLaw
  have chord := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * ι / N)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at chord
  calc
    _ = N * (‖Complex.exp (Complex.I * ((2 * Real.pi * ι / N : ℝ) : ℂ)) - 1‖ *
        ‖J - Z‖) := by rw [normLaw]
    _ ≤ N * ((2 * Real.pi * ι / N) * (‖J‖ + ‖Z‖)) := by
      gcongr
      exact norm_sub_le J Z
    _ = _ := by field_simp

/-- A one-percent magnetic-time error and a 0.01 section-geometry error
still force an order-one parallel response on both actual marked rotations. -/
theorem marked_floors {A ι j : ℝ} (hj : 0 ≤ j)
    (price : 0.99 * A ≤ ι * (j + 0.01)) :
    (15 / 32 ≤ A → ι = Real.sqrt 2 / 8 → 2.60 < j) ∧
    (33 / 64 ≤ A → ι = Real.sqrt 2 / 2 → 0.71 < j) := by
  have root : Real.sqrt 2 ≤ 1.416 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hj' : 0 ≤ j + 0.01 := by linarith only [hj]
  constructor
  · rintro A0 rfl
    have bound : Real.sqrt 2 / 8 ≤ 0.177 := by linarith only [root]
    linarith only [price, A0, mul_le_mul_of_nonneg_right bound hj']
  · rintro A0 rfl
    have bound : Real.sqrt 2 / 2 ≤ 0.708 := by linarith only [root]
    linarith only [price, A0, mul_le_mul_of_nonneg_right bound hj']

/-- The reduced distance x from mι/N to an integer is at most one half.
The N-220 quadratic-irrational separation controls the inverse multiplier of
the entire normalized roof by 48 m², independent of the device repeat count. -/
theorem uniform_inverse {N m x : ℝ} (hN : 0 < N) (hm : 0 < m) (hx : 0 ≤ x)
    (half : x ≤ 1 / 2) (separated : 1 ≤ 192 * N * m * x) :
    m / (N * (2 * |Real.sin (Real.pi * x)|)) ≤ 48 * m ^ 2 := by
  have hx' : 0 < x := by
    rcases hx.eq_or_lt with hz | h
    · rw [← hz] at separated
      linarith only [separated]
    · exact h
  have h := Real.mul_le_sin (x := Real.pi * x) (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_left half Real.pi_pos.le] :
      Real.pi * x ≤ Real.pi / 2)
  have trig : 2 * x ≤ |Real.sin (Real.pi * x)| := by
    calc
      _ = 2 / Real.pi * (Real.pi * x) := by field_simp
      _ ≤ _ := h.trans (le_abs_self _)
  apply (div_le_iff₀ (mul_pos hN (by linarith only [trig, hx']))).mpr
  have gap : 1 ≤ 48 * m * (N * (2 * |Real.sin (Real.pi * x)|)) := by
    nlinarith only [separated, mul_le_mul_of_nonneg_left trig
      (show 0 ≤ 96 * m * N by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left gap hm.le]

/-- Independently of the Fourier size, a continuous pressure derivative
vanishing on a dense set of radii in an interval leaves no pressure drop. -/
theorem flat_on_dense (p dp : ℝ → ℝ) {a b : ℝ} {D : Set ℝ} (hab : a < b)
    (cont : ContinuousOn p (Icc a b)) (grad : ∀ r ∈ Ioo a b, HasDerivAt p (dp r) r)
    (regular : ContinuousOn dp (Icc a b)) (inside : D ⊆ Icc a b)
    (dense : Icc a b ⊆ closure D) (blocked : ∀ r ∈ D, dp r = 0) : p b = p a := by
  have zero : D.EqOn dp (fun _ => 0) := blocked
  have allZero := zero.of_subset_closure regular continuousOn_const inside dense
  obtain ⟨r, hr, slope⟩ := exists_hasDerivAt_eq_slope p dp hab cont grad
  rw [allZero (Ioo_subset_Icc_self hr)] at slope
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp slope.symm).resolve_right (sub_pos.mpr hab).ne')

/-- At a genuine simple resonance, a nonvanishing force and a linearly
vanishing divisor cost a logarithm in one-sided absolute current. The radial
coordinate x is positive distance from the resonant leaf. -/
theorem logarithmic_current_cost {a b A D : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (d j : ℝ → ℂ) (ij : IntervalIntegrable (fun x => ‖j x‖) volume a b)
    (law : ∀ x ∈ Icc a b, A ≤ ‖d x * j x‖)
    (divisor : ∀ x ∈ Icc a b, ‖d x‖ ≤ D * x) :
    A * Real.log (b / a) ≤ D * ∫ x in a..b, ‖j x‖ := by
  have hr : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  have ci : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) :=
    continuousOn_id.inv₀ (fun _ hx eq => hr (eq ▸ hx))
  have h := intervalIntegral.integral_mono_on hab (ci.intervalIntegrable.const_mul A)
    (ij.const_mul D) (by
      intro x hx
      change A * x⁻¹ ≤ D * ‖j x‖
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (ha.trans_le hx.1)).mpr
      have bound := mul_le_mul_of_nonneg_right (divisor x hx) (norm_nonneg (j x))
      simpa only [norm_mul, mul_right_comm D x ‖j x‖] using (law x hx).trans
        ((norm_mul (d x) (j x)).le.trans bound))
  simpa only [intervalIntegral.integral_const_mul, integral_inv hr] using h

/-- A vanishing numerator can remove a single simple radial divisor. This
checks the continuous extension, with no plateau of positive width required. -/
theorem removable_mode (f d : ℝ → ℝ) {r f' d' : ℝ} (hf : HasDerivAt f f' r)
    (hd : HasDerivAt d d' r) (zf : f r = 0) (zd : d r = 0) (nd : d' ≠ 0) :
    Tendsto (fun x => f x / d x) (𝓝[≠] r) (𝓝 (f' / d')) := by
  have h := hf.tendsto_slope.div hd.tendsto_slope nd
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ne : x - r ≠ 0 := sub_ne_zero.mpr (by simpa using hx)
  simp [slope_def_field, zf, zd, div_div_div_cancel_right₀ ne]

/-- In a straight periodic screw pinch F is the positive integrating factor
for the radial hoop stress. The pressure profile itself need only be continuous.
The formula gives Y=|B|²+2μp with Y'=-a(Y-2μp). -/
theorem cylinder_total_pressure (F a p : ℝ → ℝ) (μ Y₀ r₀ r : ℝ)
    (cF : Continuous F) (ca : Continuous a) (cp : Continuous p)
    (factor : HasDerivAt F (a r * F r) r) (pos : F r ≠ 0) :
    let Y := fun x => (Y₀ + ∫ t in r₀..x, 2 * μ * F t * a t * p t) / F x
    HasDerivAt Y (-a r * (Y r - 2 * μ * p r)) r := by
  let G := fun t => 2 * μ * F t * a t * p t
  have cG : Continuous G := by dsimp [G]; fun_prop
  have dG := intervalIntegral.integral_hasDerivAt_right (cG.intervalIntegrable r₀ r)
    (cG.stronglyMeasurableAtFilter _ _) cG.continuousAt
  convert (dG.const_add Y₀).div factor pos using 1
  dsimp [G]
  field_simp
  ring

end PlasmaLean.Design.ResonantPressureCurrent
