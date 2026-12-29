/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularModes

/-! # Exact and bounded eigenvalues of the six-jump angular generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}


/-- The sign is chosen for the negative angular generator. -/
def rate (k : Mode) (ν γ : ℝ) := (1-eigen (angularStep ν γ) k)/γ

def level : Mode → ℝ
  | .scalar => 0
  | .dipole => 2
  | .diagonal | .mixed => 6

def radial (k : Mode) (θ : ℝ) :=
  match k with
  | .scalar => 0
  | .dipole => 2*Real.sinc (θ/2)^2
  | .diagonal => 6*Real.sinc θ^2
  | .mixed => 2*Real.sinc (θ/2)^2 + 4*Real.sinc θ^2

theorem dipole_rate (ν γ : ℝ) :
    rate .dipole ν γ = 2*(1-Real.cos (angularStep ν γ))/(3*γ) := by
  simp only [rate,eigen,angularFactor,div_eq_mul_inv,mul_inv_rev]
  ring

theorem diagonal_rate (ν γ : ℝ) :
    rate .diagonal ν γ = Real.sin (angularStep ν γ)^2/γ := by
  rw [rate,eigen,Real.sin_sq]

theorem mixed_rate (ν γ : ℝ) :
    rate .mixed ν γ =
      (3-2*Real.cos (angularStep ν γ)-Real.cos (2*angularStep ν γ))/(3*γ) := by
  simp only [rate,eigen,div_eq_mul_inv,mul_inv_rev]
  ring

theorem sinc_sin (θ : ℝ) : Real.sinc θ * θ = Real.sin θ := by
  by_cases p : θ = 0
  · simp [p]
  rw [Real.sinc_of_ne_zero p,div_mul_cancel₀ _ p]

theorem one_cos (θ : ℝ) : 1-Real.cos θ = Real.sinc (θ/2)^2*θ^2/2 := by
  have h := Real.cos_two_mul' (θ/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [show Real.sinc (θ/2)^2*θ^2/2 = 2*(Real.sinc (θ/2)*(θ/2))^2 by ring,sinc_sin]
  linear_combination -h - Real.sin_sq_add_cos_sq (θ/2)

theorem complement (k : Mode) (θ : ℝ) :
    1-eigen θ k = radial k θ * θ^2/6 := by
  cases k with
  | scalar => simp [eigen,radial]
  | dipole =>
    simp only [eigen,radial,angularFactor]
    linear_combination 2/3 * one_cos θ
  | diagonal =>
    simp only [eigen,radial]
    rw [show 6*Real.sinc θ^2*θ^2/6 = (Real.sinc θ*θ)^2 by ring,sinc_sin,Real.sin_sq]
  | mixed =>
    simp only [eigen,radial]
    rw [show (2*Real.sinc (θ/2)^2 + 4*Real.sinc θ^2)*θ^2/6 =
      2/3*(Real.sinc (θ/2)^2*θ^2/2)+2/3*(Real.sinc θ*θ)^2 by ring,
      ← one_cos,sinc_sin,Real.cos_two_mul',Real.sin_sq]
    ring

theorem radial_nonneg (k : Mode) (θ : ℝ) : 0 ≤ radial k θ := by
  cases k <;> simp only [radial] <;> positivity

theorem radial_bound (k : Mode) (θ : ℝ) : radial k θ ≤ level k := by
  have h (x : ℝ) : Real.sinc x ^ 2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one x) 2
  cases k <;> simp only [level,radial] <;> linarith only [h θ,h (θ/2)]

theorem rate_nonneg (k : Mode) (ν : ℝ) {γ : ℝ} (h : 0 ≤ γ) :
    0 ≤ rate k ν γ := by
  rw [rate,complement]
  exact div_nonneg (div_nonneg (mul_nonneg (radial_nonneg ..) (sq_nonneg _)) (by norm_num)) h

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
