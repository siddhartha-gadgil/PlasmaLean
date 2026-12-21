/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularModeCohomology
public import PlasmaLean.Design.CircularNewtonDisc


/-! # Dependence of the cohomological solution on the pressure parameter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

theorem hol_sum {ρ : ℝ} {g : Mode → ℂ → ℂ} {u : Mode → ℝ} (su : Summable u)
    (bd : ∀ k, ∀ t ∈ ball (0 : ℂ) ρ, ‖g k t‖ ≤ u k)
    (hol : ∀ k, DifferentiableOn ℂ (g k) (ball 0 ρ)) :
    DifferentiableOn ℂ (fun t => ∑' k, g k t) (ball 0 ρ) := by
  apply (tendstoUniformlyOn_tsum su bd).tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
  exact Eventually.of_forall fun _ => DifferentiableOn.fun_sum fun i _ => hol i

variable {f : ℂ → Angles → ℂ} {s σ A ρ γ ω : ℝ}
    (hp : 0 < γ) (hg : γ ≤ 1) (hw : ω ∈ retained γ 3) (ha : 0 ≤ A)
    (hs : 0 < σ) (hu : σ ≤ 1) (lt : σ < s)
    (hf : ∀ t ∈ ball (0:ℂ) ρ, StripFunction s A (f t))
    (hol : ∀ k, DifferentiableOn ℂ (fun t => coeff2 (f t) k) (ball 0 ρ))
    (z : Angles) (hz : z ∈ strip (s-σ))

include hp hg hw ha hs hu lt hf hol hz

theorem primitive_parameter :
    DifferentiableOn ℂ (fun t => primitive ω (f t) z) (ball 0 ρ) := by
  have half := half_pos hs
  have pos := div_nonneg ha hp.le
  rw [show s-σ = s-σ/2-σ/2 by ring] at hz
  apply hol_sum (g := fun k t => invert ω (coeff2 (f t)) k * wave k z)
    (major_sum pos half (by linarith) 3).1
  · intro k t ht
    have inv := invert_decay hp hg hw ha
      ((hf t ht).decay (r := s-σ/2) (by linarith) (by linarith))
    exact (inv.term hz k).trans (major_bound pos half 3 k)
  · exact fun k => ((hol k).div_const _).mul_const _

theorem primitive_deriv_parameter (v : Angles) :
    DifferentiableOn ℂ (fun t => fderiv ℂ (primitive ω (f t)) z v) (ball 0 ρ) := by
  have half := half_pos hs
  have pos := div_nonneg ha hp.le
  have us : σ/2 ≤ 1 := by linarith
  rw [show s-σ = s-σ/2-σ/2 by ring] at hz
  have inv (t : ℂ) (ht : t ∈ ball 0 ρ) := invert_decay hp hg hw ha
    ((hf t ht).decay (r := s-σ/2) (by linarith) (by linarith))
  refine (hol_sum (g := fun k t => invert ω (coeff2 (f t)) k * wave k z * phaseK k v)
    ((major_sum pos half us 4).1.mul_right ‖v‖) ?_ ?_).congr
      (fun t ht => (inv t ht).apply pos half us hz v)
  · intro k t ht
    exact ((modeD (invert ω (coeff2 (f t))) k z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((inv t ht).dterm pos half hz k) (norm_nonneg _))
  · exact fun k => (((hol k).div_const _).mul_const _).mul_const _

end PlasmaLean.Circular.CoilControl.Newton
