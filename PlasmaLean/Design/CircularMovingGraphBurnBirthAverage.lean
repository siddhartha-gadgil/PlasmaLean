/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBirthWindow
public import PlasmaLean.Design.CircularMovingGraphAngularSphere

/-! # Isotropic two-body birth power -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

theorem solid_pos : 0 < solidAngle.real univ := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.mp
    (volume : Measure Space).toSphere_ne_zero) (measure_ne_top _ _)

private theorem odd_kick (d t T a n : ℝ) (p : Space × Space) :
    (∫ ω : Direction, 2*⟪drift d t T a n p,kick d t T a n p ω⟫ ∂solidAngle) = 0 := by
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  let g := fun ω : Space => 2*⟪drift d t T a n p,kick d t T a n p ω⟫
  have h := (preserves_solidAngle e).integral_comp (onDirections e).measurableEmbedding
    (fun ω => g ω)
  change (∫ ω : Direction, g (-(ω : Space)) ∂solidAngle) =
    ∫ ω : Direction, g ω ∂solidAngle at h
  have z (ω : Space) : g (-ω) = - g ω := by simp only [g,kick,smul_neg,inner_neg_right,mul_neg]
  simp_rw [z,integral_neg] at h
  change (∫ ω : Direction, g ω ∂solidAngle) = 0
  linarith

namespace BirthMass
variable {d t T a n : ℝ} {p : Space × Space} {k c : ℝ → ℝ} (h : BirthMass d t a n)
include h

theorem average_alpha (pt : 0 < T) (hp : incident T p ∈ Icc 0 400) :
    (∫ ω : Direction, alphaEnergy d t T a n p ω ∂solidAngle)/solidAngle.real univ =
      rawAlpha d t T a n p := by
  have i : Integrable (fun ω : Direction => 2*⟪drift d t T a n p,kick d t T a n p ω⟫)
      solidAngle := by
    have co : Continuous (fun ω : Direction => 2*⟪drift d t T a n p,kick d t T a n p ω⟫) := by
      unfold kick
      fun_prop
    exact co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (ω : Direction) := h.alpha_expansion pt hp (show ‖(ω : Space)‖ = 1 by simp)
  simp_rw [e]
  rw [integral_add (integrable_const _) i,odd_kick,add_zero,integral_const,smul_eq_mul,
    mul_div_cancel_left₀ _ solid_pos.ne']

theorem power_eq (pt : 0 < T) (off : ∀ y ≥ 200, c y = 0) (p : Space × Space) :
    alphaMean d t T a n p * accepted c k d t T p =
      ((∫ ω : Direction, alphaEnergy d t T a n p ω ∂solidAngle)/solidAngle.real univ) *
        accepted c k d t T p := by
  by_cases z : accepted c k d t T p = 0
  · simp only [z,mul_zero]
  rw [h.average_alpha pt (incident_support pt off z).1,h.alpha_weighted pt off]

end BirthMass

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
