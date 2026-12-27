/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGauge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Bounds on the constant Fourier coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real MeasureTheory Filter

theorem mode_integral (q : ℕ) (hq : 0 < q) (a : ℂ) :
    (∫ t in (0:ℝ)..2*π, (a*wave q t).re) = 0 := by
  let F := fun t => (a*wave q t).re
  have per : Function.Periodic F (2*π) := by
    have e : wave q (2*π) = 1 := by
      unfold wave
      push_cast
      rw [mul_assoc,Complex.exp_natCast_mul,Complex.exp_two_pi_mul_I,one_pow]
    intro t
    simp only [F,wave_add,e,mul_one]
  let d := π/q
  have anti : (fun t => F (t+d)) = fun t => -F t := by
    have e : wave q d = -1 := by
      unfold wave d
      rw [mul_div_cancel₀ π (by positivity : (q:ℝ) ≠ 0),Complex.exp_pi_mul_I]
    funext t
    simp [F,wave_add,e]
    ring
  have eq := intervalIntegral.integral_comp_add_right (a := 0) (b := 2*π) F d
  rw [show (∫ t in (0:ℝ)..2*π, F (t+d)) = ∫ t in (0:ℝ)..2*π, -F t by rw [anti],
    intervalIntegral.integral_neg,zero_add,add_comm (2*π),per.intervalIntegral_add_eq _ 0,
    zero_add] at eq
  change (∫ t in (0:ℝ)..2*π, F t) = 0
  linarith

/-- The series of positive modes has mean zero under absolute summability. -/
theorem SummableWaves.integral_zero {a : ℕ → ℂ} (ha : SummableWaves a) :
    (∫ t in (0:ℝ)..2*π, series a t) = 0 := by
  let F := fun (i : ℕ) (t : ℝ) => (a (i+1)*wave (i+1) t).re
  have c (i : ℕ) : Continuous (F i) := by unfold F wave; fun_prop
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := 0) (b := 2*π) (μ := volume) (F := F) (f := series a)
    (fun i _ => ‖a (i+1)‖) (fun i => (c i).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun t _ => by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,wave_norm,mul_one]))
    (Eventually.of_forall fun _ _ => ha) intervalIntegrable_const
    (Eventually.of_forall fun t _ => (ha.eval t).hasSum)
  rw [← h.tsum_eq]
  have hz (i : ℕ) : (∫ t in (0:ℝ)..2*π, F i t) = 0 := mode_integral (i+1) (Nat.succ_pos i) _
  simp [hz]

/-- The constant coefficient is the integral mean over a full turn. -/
theorem FourierData.integral {τ m : ℝ} {f : ℝ → ℝ} (d : FourierData τ f m) :
    (∫ t in (0:ℝ)..2*π, f t) = 2*π*m := by
  obtain ⟨a,ha,_,eq⟩ := d
  rw [funext eq,intervalIntegral.integral_add intervalIntegrable_const
    (ha.cont.intervalIntegrable ..),ha.integral_zero,add_zero,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul]

/-- Every pointwise lower or upper bound also bounds the mean. -/
theorem FourierData.mean_bound {τ m l u : ℝ} {f : ℝ → ℝ} (d : FourierData τ f m)
    (hl : ∀ t, l ≤ f t) (hu : ∀ t, f t ≤ u) : l ≤ m ∧ m ≤ u := by
  have hp : 0 < 2*π := by positivity
  have hc : Continuous f := by
    obtain ⟨a,ha,_,eq⟩ := d
    rw [funext eq]
    exact continuous_const.add ha.cont
  have hi := hc.intervalIntegrable (0:ℝ) (2*π) (μ := volume)
  have lo := intervalIntegral.integral_mono hp.le intervalIntegrable_const hi hl
  have up := intervalIntegral.integral_mono hp.le hi intervalIntegrable_const hu
  rw [d.integral,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at lo up
  exact ⟨le_of_mul_le_mul_left lo hp,le_of_mul_le_mul_left up hp⟩

end PlasmaLean.Circular.Construction.Flow.CircleEquation
