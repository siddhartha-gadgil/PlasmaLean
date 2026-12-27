/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompensatedJump

/-! # Compensated momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Compensated
open Fields MeasureTheory Set Filter Topology Real Metric Bath
open scoped RealInnerProductSpace

variable {ε q ν : ℝ} {H : ℝ → ℝ} {E p : ℝ → Space} {A V : Space} {t : ℝ}

def k (ε : ℝ) (H : ℝ → ℝ) (r : ℝ) := H r*w ε r

def dg (ε : ℝ) (H : ℝ → ℝ) (E p A V : Space) :=
  deriv (k ε H) ‖p‖ * (⟪p,V⟫ / ‖p‖) * ⟪p,E⟫ +
    k ε H ‖p‖ * (⟪p,A⟫+⟪V,E⟫)

def drift (ε : ℝ) (H : ℝ → ℝ) (E p A V : Space) :=
  w ε ‖p‖ * (dg ε H E p A V - 2*(w ε ‖p‖ * ⟪p,V⟫)*(1+g ε H E p))

theorem norm_rate (hp : HasDerivAt p V t) (np : 0 < ‖p t‖) :
    HasDerivAt (fun s => ‖p s‖) (⟪p t,V⟫ / ‖p t‖) t := by
  have d := hp.norm_sq.sqrt (by positivity)
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at d
  rwa [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at d

theorem drift_eq (hp : HasDerivAt p V t) (he : HasDerivAt E A t)
    (np : 0 < ‖p t‖) (dh : DifferentiableAt ℝ (k ε H) ‖p t‖) :
    HasDerivAt (fun s => test ε H (E s) (p s)) (drift ε H (E t) (p t) A V) t := by
  have j := (dh.hasDerivAt.comp t (norm_rate hp np)).mul (hp.inner ℝ he)
  have b := (hp.norm_sq.const_add (ε^2)).inv (by dsimp; positivity)
  have h := b.mul (j.const_add 1)
  convert h using 1
  · rfl
  unfold drift dg g k w
  simp only [Pi.inv_apply,Pi.mul_apply,Function.comp_apply,div_eq_mul_inv,← inv_pow]
  ring

theorem generator_limit (hp : HasDerivAt p V t) (he : HasDerivAt E A t)
    (np : 0 < ‖p t‖) (dh : DifferentiableAt ℝ (k ε H) ‖p t‖)
    (pn : 0 ≤ ν) (force : ⟪p t,V⟫ = q*⟪p t,E t⟫) :
    Tendsto (fun h => deriv (fun s => test ε H (E s) (p s)) t +
      jump ν ε H (E t) (p t) h) (𝓝[>] 0)
      (𝓝 (w ε ‖p t‖ * (dg ε H (E t) (p t) A V -
       2*((q+ν*H ‖p t‖)+q*g ε H (E t) (p t))*(w ε ‖p t‖ * ⟪p t,E t⟫)))) := by
  rw [(drift_eq hp he np dh).deriv]
  convert (jump_limit pn ε H (E t) (p t)).const_add (drift ε H (E t) (p t) A V) using 2
  unfold drift
  rw [force]
  unfold g
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Compensated
