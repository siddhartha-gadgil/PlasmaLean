/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Finite-pulse virial wall-force test

The two scalar moment equations come from total energy and momentum
balance, including the outward momentum flux and the stored rest energy.
Here T is in seconds, the stress trace and wall-force moment in joules.
The triangular integral has units J s². -/

public section
noncomputable section

namespace PlasmaLean.Design.FinitePulseVirial

open Set MeasureTheory
open scoped RealInnerProductSpace

/-- Integral against min(t,T−t) over a nonnegative pulse. -/
def tent (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in 0..T/2, t*f t) + ∫ t in T/2..T, (T-t)*f t

/-- A split endpoint identity from M'=A and I'=M+D. D carries the
energy sources and surface energy flow weighted by the spatial test. -/
theorem tent_momentum {T : ℝ} (hT : 0 ≤ T) (I M A D : ℝ → ℝ)
    (hM : Continuous M) (hA : Continuous A) (hD : Continuous D)
    (momentum : ∀ t ∈ Icc 0 T, HasDerivAt M (A t) t)
    (energy : ∀ t ∈ Icc 0 T, HasDerivAt I (M t + D t) t) :
    tent T A = I T - 2*I (T/2) + I 0 +
      (∫ t in 0..T/2, D t) - ∫ t in T/2..T, D t := by
  have h0 : 0 ≤ T/2 := by linarith
  have h1 : T/2 ≤ T := by linarith
  have left := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := T/2) (u := fun t : ℝ => t) (u' := fun _ => 1) (v := M) (v' := A)
    continuous_id.continuousOn hM.continuousOn (fun x _ => hasDerivAt_id x)
    (fun x hx => momentum x (by
      rw [min_eq_left h0, max_eq_right h0] at hx
      exact ⟨hx.1.le, hx.2.le.trans h1⟩)) intervalIntegrable_const (hA.intervalIntegrable _ _)
  have right := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := T/2) (b := T) (u := fun t : ℝ => T-t) (u' := fun _ => -1) (v := M) (v' := A)
    (continuous_const.sub continuous_id).continuousOn hM.continuousOn
    (fun x _ => by simpa using (hasDerivAt_id x).const_sub T)
    (fun x hx => momentum x (by
      rw [min_eq_left h1, max_eq_right h1] at hx
      exact ⟨h0.trans hx.1.le, hx.2.le⟩)) intervalIntegrable_const (hA.intervalIntegrable _ _)
  have primitive {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b) :
      (∫ t in a..b, M t) + ∫ t in a..b, D t = I b - I a := by
    rw [← intervalIntegral.integral_add (hM.intervalIntegrable _ _) (hD.intervalIntegrable _ _)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => energy x (by
      rw [uIcc_of_le hab] at hx
      exact ⟨ha.trans hx.1, hx.2.trans hb⟩)) ((hM.add hD).intervalIntegrable _ _)
  simp only [one_mul, zero_mul, sub_self, neg_one_mul,
    intervalIntegral.integral_neg] at left right
  unfold tent
  linarith only [left, right, primitive (a := 0) le_rfl h1 h0,
    primitive (b := T) h0 le_rfl h1]

/-- Normalization: integrating a constant wall-force moment produces one
quarter of its value times the squared pulse duration. -/
theorem tent_const {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    tent T (fun _ => c) = c*T^2/4 := by
  have h := tent_momentum hT (fun t => c*t^2/2) (fun t => c*t) (fun _ => c) (fun _ => 0)
    (by fun_prop) continuous_const continuous_const
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul c)
    (fun t _ => by
      convert (((hasDerivAt_id t).pow 2).const_mul c).div_const 2 using 1
      all_goals simp [Pi.pow_apply]
      ring)
  simp only [intervalIntegral.integral_zero] at h
  rw [h]
  ring

/-- Monotonicity of the actual triangular time integral on a pulse. -/
theorem tent_mono {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ t ∈ Icc 0 T, f t ≤ g t) : tent T f ≤ tent T g := by
  have h0 : 0 ≤ T/2 := by linarith
  have h1 : T/2 ≤ T := by linarith
  apply add_le_add
  · apply intervalIntegral.integral_mono_on h0
      ((continuous_id.mul hf).intervalIntegrable _ _)
      ((continuous_id.mul hg).intervalIntegrable _ _)
    exact fun x hx => mul_le_mul_of_nonneg_left (h x ⟨hx.1, hx.2.trans h1⟩) hx.1
  · apply intervalIntegral.integral_mono_on h1
      (((continuous_const.sub continuous_id).mul hf).intervalIntegrable _ _)
      (((continuous_const.sub continuous_id).mul hg).intervalIntegrable _ _)
    exact fun x hx => mul_le_mul_of_nonneg_left (h x ⟨h0.trans hx.1,hx.2⟩) (sub_nonneg.mpr hx.2)

/-- The sealed-pulse wall load. Here K is a kinetic energy floor, and
|I|≤R comes from the total energy and the centered spatial weight. -/
theorem sealed_wall_floor {T K R : ℝ} (hT : 0 < T) (I M bulk wall : ℝ → ℝ)
    (hM : Continuous M) (hb : Continuous bulk) (hw : Continuous wall)
    (momentum : ∀ t ∈ Icc 0 T, HasDerivAt M (bulk t - wall t) t)
    (energy : ∀ t ∈ Icc 0 T, HasDerivAt I (M t) t)
    (cap : ∀ t ∈ Icc 0 T, |I t| ≤ R) (floor : ∀ t ∈ Icc 0 T, K ≤ bulk t) :
    K - 16*R/T^2 ≤ 4*tent T wall/T^2 := by
  have balance := tent_momentum hT.le I M (fun t => bulk t - wall t) (fun _ => 0)
    hM (hb.sub hw) continuous_const momentum (by simpa using energy)
  simp only [intervalIntegral.integral_zero, add_zero, sub_zero] at balance
  have rise := tent_mono hT.le continuous_const hb floor
  rw [tent_const hT.le] at rise
  have lin : tent T (fun t => bulk t - wall t) = tent T bulk - tent T wall := by
    have part (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
        (∫ t in a..b, g t*(bulk t-wall t)) =
        (∫ t in a..b, g t*bulk t) - ∫ t in a..b, g t*wall t := by
      simp_rw [mul_sub]
      exact intervalIntegral.integral_sub ((hg.mul hb).intervalIntegrable _ _)
        ((hg.mul hw).intervalIntegrable _ _)
    unfold tent
    rw [part (fun t => t) continuous_id, part (fun t => T-t) (continuous_const.sub continuous_id)]
    ring
  rw [lin] at balance
  have hmid := (abs_le.mp (cap (T/2) ⟨by linarith,by linarith⟩)).1
  have hstart := (abs_le.mp (cap 0 ⟨le_rfl,hT.le⟩)).2
  have hend := (abs_le.mp (cap T ⟨hT.le,le_rfl⟩)).2
  rw [sub_div' (ne_of_gt (sq_pos_of_pos hT)), div_le_div_iff_of_pos_right (sq_pos_of_pos hT)]
  linarith

/-- Equal cut flux supplies orthogonality in the magnetic L² space.
The excess trace energy of the field is then a squared distance. -/
theorem magnetic_trace_excess {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B H : V) (μ : ℝ) (orth : ⟪B - H, H⟫ = 0) :
    (‖B‖ ^ 2 - ‖H‖ ^ 2) / (2 * μ) = ‖B - H‖ ^ 2 / (2 * μ) := by
  have hp := norm_add_sq_real (B - H) H
  rw [sub_add_cancel, orth] at hp
  congr 1
  linarith

/-- For a massive relativistic particle p·v is at least its kinetic
energy at every momentum, including rest. mC is its rest energy mc². -/
theorem particle_trace_floor {mC γ : ℝ} (hm : 0 ≤ mC) (hγ : 1 ≤ γ) :
    mC*(γ-1) ≤ mC*(γ-1/γ) := by
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ((div_le_one (by linarith)).mpr hγ) γ) hm

/-- The centered spatial energy moment is bounded by its tested
oscillation times total conserved energy, including particle rest energies.
Here weight bounds |F−mid F| and c is the speed of light. -/
theorem moment_cap {X : Type*} [MeasurableSpace X] {ν : Measure X} {u F : X → ℝ}
    {weight E c : ℝ} (hweight : 0 ≤ weight) (hc : 0 < c) (hu : Integrable u ν)
    (hFu : Integrable (fun x => F x * u x) ν) (hpos : 0 ≤ᵐ[ν] u)
    (hF : ∀ᵐ x ∂ν, |F x| ≤ weight) (hE : ∫ x, u x ∂ν ≤ E) :
    |(∫ x, F x*u x ∂ν)/c^2| ≤ weight*E/c^2 := by
  rw [abs_div, abs_of_pos (sq_pos_of_pos hc)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg c)
  calc
    _ ≤ ∫ x, |F x*u x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, weight*u x ∂ν := integral_mono_ae hFu.abs (hu.const_mul weight) (by
      filter_upwards [hpos,hF] with x hx hFx
      rw [abs_mul, abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right hFx hx)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hE hweight

/-- An energy floor and measured upper wall reaction cannot persist
beyond this horizon. E is the total stored energy cap and h the
oscillation of |x−o|²/2, giving the SI coefficient eight. -/
theorem excludes_long_pulse {T K W E h c load : ℝ} (hT : 0 < T) (hc : 0 < c)
    (virial : K - 16 * (h * E / (2 * c ^ 2)) / T ^ 2 ≤ load) (measured : load ≤ W)
    (horizon : 8 * E * h < (K - W) * c ^ 2 * T ^ 2) : False := by
  have hd : 0 < c ^ 2 * T ^ 2 := by positivity
  have hb := (le_div_iff₀ hd).mp (show K - W ≤ (8 * E * h) / (c ^ 2 * T ^ 2) by
    have hid : 8 * E * h / (c ^ 2 * T ^ 2) = 16 * (h * E / (2 * c ^ 2)) / T ^ 2 := by ring
    rw [hid]
    linarith)
  nlinarith only [hb, horizon]

end PlasmaLean.Design.FinitePulseVirial
