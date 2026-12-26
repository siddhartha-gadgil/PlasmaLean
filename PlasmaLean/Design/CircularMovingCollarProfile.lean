/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyReal

/-! # Flat collar extensions with cost linear in the mode weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Metric MeasureTheory
open scoped ContDiff

variable {b : ℝ → ℝ} {r ρ : ℝ}

def profile (b : ℝ → ℝ) (r t : ℝ) : ℝ := b (r*t)

def profileEnergy (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t : ℝ, (deriv b t)^2 + r^2 * (b t)^2

theorem profile_deriv (cb : Differentiable ℝ b) (r t : ℝ) :
    deriv (profile b r) t = deriv b (r*t) * r := by
  have h : HasDerivAt (fun x => r*x) r t := by
    simpa using (hasDerivAt_id' t).const_mul r
  exact ((cb (r*t)).hasDerivAt.comp t h).deriv

theorem profile_energy (cb : Differentiable ℝ b) (pr : 0 < r) :
    profileEnergy (profile b r) r = r * profileEnergy b 1 := by
  let f := fun t : ℝ => (deriv b t)^2 + (b t)^2
  have e (t : ℝ) : (deriv (profile b r) t)^2 + r^2 * (profile b r t)^2 =
      r^2 * f (r*t) := by
    rw [profile_deriv cb]
    unfold profile f
    ring
  unfold profileEnergy
  simp_rw [e,one_pow,one_mul]
  rw [integral_const_mul,Measure.integral_comp_mul_left f r,abs_of_pos (inv_pos.mpr pr),smul_eq_mul]
  change r^2 * (r⁻¹ * ∫ x, f x) = r * ∫ x, f x
  field_simp

theorem profile_support (supp : Function.support b ⊆ ball 0 ρ) (pr : 0 < r) :
    Function.support (profile b r) ⊆ ball 0 (ρ/r) := by
  intro t ht
  have h := supp (show r*t ∈ Function.support b from ht)
  rw [mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos pr,mul_comm] at h
  rwa [mem_ball,Real.dist_eq,sub_zero,lt_div_iff₀ pr]

theorem profile_integrable (cb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b) (r : ℝ) :
    Integrable (fun t : ℝ => (deriv b t)^2 + r^2 * (b t)^2) := by
  have cd := cb.continuous_deriv (by simp)
  apply ((cd.pow 2).add (continuous_const.mul (cb.continuous.pow 2))).integrable_of_hasCompactSupport
  simp only [sq]
  exact (kb.deriv.mul_left (f := deriv b)).add ((kb.mul_left (f := b)).mul_left
    (f := fun _ => r*r))

/-- A single profile works at every frequency. Its rescaling preserves the trace and
shrinks the supporting interval to radius ρ/r. -/
theorem collar_profile (pρ : 0 < ρ) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b 0 = 1 ∧
      Function.support b = ball 0 ρ ∧ ∀ r : ℝ, 1 ≤ r →
        ContDiff ℝ ∞ (profile b r) ∧ HasCompactSupport (profile b r) ∧
        profile b r 0 = 1 ∧ Function.support (profile b r) ⊆ ball 0 (ρ/r) ∧
        Integrable (fun t => (deriv (profile b r) t)^2 + r^2 * (profile b r t)^2) ∧
        profileEnergy (profile b r) r = r * profileEnergy b 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨ρ/2,ρ,half_pos pρ,half_lt_self pρ⟩
  have cb : ContDiff ℝ ∞ b := b.contDiff
  have hb : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  refine ⟨b,cb,b.hasCompactSupport,hb,b.support_eq,?_⟩
  intro r hr
  have pr := zero_lt_one.trans_le hr
  have s := profile_support (ρ := ρ) b.support_eq.subset pr
  have c : ContDiff ℝ ∞ (profile b r) := cb.comp (contDiff_const.mul contDiff_id)
  have k := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (s.trans ball_subset_closedBall)
  exact ⟨c,k,by simp [profile,hb],s,profile_integrable c k r,
    profile_energy (cb.differentiable (by simp)) pr⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
