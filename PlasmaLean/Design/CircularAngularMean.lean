/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCorrections

/-! # Cancellation of the angular forcing mean -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

theorem FourierData.continuous {τ m : ℝ} {f : ℝ → ℝ} (d : FourierData τ f m) :
    Continuous f := by
  obtain ⟨a,ha,_,eq⟩ := d
  rw [funext eq]
  exact continuous_const.add ha.cont

theorem FourierData.mean_unique {τ m n : ℝ} {f : ℝ → ℝ} (d : FourierData τ f m)
    (e : FourierData τ f n) : m = n :=
  mul_left_cancel₀ two_pi_pos.ne' (d.integral.symm.trans e.integral)

theorem angular_mean {τ b t M D₀ Z₀ C₀ : ℝ} {D C w z : ℝ → ℝ}
    (fd : FourierData τ (fun x => D x + C x*w x) D₀)
    (fz : FourierData τ (fun x => C x*z x) Z₀) (fc : FourierData τ C C₀)
    (ma : -Z₀*b+C₀*t = -D₀)
    (fa : FourierData τ (fun x => D x + C x*(w x - b*z x + t)) M) : M = 0 := by
  have hd := fd.continuous.intervalIntegrable (0:ℝ) (2*π) (μ := volume)
  have hz := ((continuous_const (y := b)).mul fz.continuous).intervalIntegrable
    (0:ℝ) (2*π) (μ := volume)
  have hc := ((continuous_const (y := t)).mul fc.continuous).intervalIntegrable
    (0:ℝ) (2*π) (μ := volume)
  have eq : (fun x => D x + C x*(w x - b*z x + t)) =
      fun x => (D x + C x*w x) - b*(C x*z x) + t*C x := by
    funext x
    ring
  have h := fa.integral
  rw [eq] at h
  erw [intervalIntegral.integral_add (hd.sub hz) hc,intervalIntegral.integral_sub hd hz,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    fd.integral,fz.integral,fc.integral] at h
  apply mul_left_cancel₀ two_pi_pos.ne'
  linear_combination -h + 2*π*ma

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
