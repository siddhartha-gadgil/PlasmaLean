/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalBand
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Fractional Sobolev norm of a single normal profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology MeasureTheory Real Metric Fields
open CoilControl CoilControl.Newton Frequency CurvedFace
open scoped ContDiff FourierTransform SchwartzMap
namespace LiftAudit.Collar
/-- Squared Bessel potential norm of order s+1/2 in a product collar,
before summing the tangential modes. We use the sum of the two powers
as the weight on the dual cylinder. -/
def cost (s : ℕ) (r : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℝ :=
  (r^(2*s+1) + |ξ|^(2*s+1)) * ‖𝓕 f ξ‖^2

theorem finite (s : ℕ) (r : ℝ) {f : ℝ → ℂ} (k : HasCompactSupport f)
    (h : ContDiff ℝ ∞ f) : Integrable (cost s r f) := by
  let ψ := 𝓕 (k.toSchwartzMap h)
  have v : ⇑ψ = 𝓕 f := SchwartzMap.fourier_coe _
  have q := ((ψ.integrable.norm.const_mul (r^(2*s+1))).add
    (ψ.integrable_pow_mul volume (2*s+1))).mul_const (SchwartzMap.seminorm ℝ 0 0 ψ)
  unfold cost
  rw [← v]
  apply q.mono
  · exact (show Continuous (fun ξ : ℝ => (r^(2*s+1) + |ξ|^(2*s+1)) * ‖ψ ξ‖^2)
      by fun_prop).aestronglyMeasurable
  filter_upwards with ξ
  simp only [Pi.add_apply,Real.norm_eq_abs,← add_mul,sq,← mul_assoc,abs_mul,abs_norm]
  gcongr
  exact (SchwartzMap.norm_le_seminorm ℝ ψ ξ).trans (le_abs_self _)

def stretch (b : ℝ → ℝ) (r : ℝ) (a : ℂ) (t : ℝ) := (b (r*t) : ℂ) * a

theorem transform {r : ℝ} (p : 0 < r) (b : ℝ → ℝ) (a : ℂ) (ξ : ℝ) :
    𝓕 (stretch b r a) (r*ξ) = ((r⁻¹ : ℝ) : ℂ) * (𝓕 (fun t => (b t : ℂ)) ξ * a) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_mul_const,
    ← Complex.real_smul, ← abs_of_pos (inv_pos.mpr p), ← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with t
  rw [show t*(r*ξ) = r*t*ξ by ring,stretch,smul_mul_assoc]

theorem cost_scale (s : ℕ) {r : ℝ} (p : 0 < r) (b : ℝ → ℝ) (a : ℂ) :
    (∫ ξ, cost s r (stretch b r a) ξ) =
      (r^s * ‖a‖)^2 * (∫ ξ, cost s 1 (fun t => (b t : ℂ)) ξ) := by
  have e (ξ : ℝ) : cost s r (stretch b r a) (r*ξ) =
      (r⁻¹ * (r^s * ‖a‖)^2) * cost s 1 (fun t => (b t : ℂ)) ξ := by
    rw [cost,transform p,abs_mul,abs_of_pos p,norm_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),cost,one_pow,mul_pow,
      pow_succ r,mul_comm 2 s,pow_mul]
    field_simp
  have h := congrArg (fun f : ℝ → ℝ => ∫ ξ, f ξ) (funext e)
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr p),smul_eq_mul,
    integral_const_mul,mul_assoc] at h
  exact mul_left_cancel₀ (inv_ne_zero p.ne') h

end LiftAudit.Collar

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
