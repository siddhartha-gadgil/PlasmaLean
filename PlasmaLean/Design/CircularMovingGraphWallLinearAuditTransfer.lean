/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditLift

/-! # Transport of the full first order energy to the moved torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {Ψ : Space ≃ₜ Space} {Z : Space → Space} {D : Set Space}

def density (Z : Space → Space) (x : Space) := ‖fderiv ℝ Z x‖^2 + ‖Z x‖^2

theorem density_nonneg (Z : Space → Space) (x : Space) : 0 ≤ density Z x := by
  unfold density
  positivity

theorem density_continuous (c : ContDiff ℝ 1 Z) : Continuous (density Z) :=
  ((c.continuous_fderiv one_ne_zero).norm.pow 2).add (c.continuous.norm.pow 2)

theorem density_support (Z : Space → Space) : tsupport (density Z) ⊆ tsupport Z := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra n
  have e := notMem_tsupport_iff_eventuallyEq.mp n
  apply hx
  simp [density,e.fderiv_eq,e.self_of_nhds]

theorem density_integrable (c : ContDiff ℝ 1 Z) (k : HasCompactSupport Z) :
    Integrable (density Z) := (density_continuous c).integrable_of_hasCompactSupport
  (k.of_isClosed_subset (isClosed_tsupport _) (density_support _))

theorem energy_on (s : tsupport Z ⊆ D) :
    motionEnergy Z = ∫ x in D, density Z x := by
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x h => image_eq_zero_of_notMem_tsupport (fun hx => h (s (density_support Z hx))))

theorem transfer_support (Ψ : Space ≃ₜ Space) (Z : Space → Space) :
    tsupport (Z ∘ Ψ.symm) ⊆ Ψ '' tsupport Z := by
  apply closure_minimal _ (Ψ.isClosedMap _ (isClosed_tsupport _))
  exact fun x h => ⟨Ψ.symm x,subset_closure h,Ψ.apply_symm_apply x⟩

theorem transfer (r : RegularMove Ψ) (c : IsCompact D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Z : Space → Space, ContDiff ℝ 1 Z → tsupport Z ⊆ D →
      motionEnergy (Z ∘ Ψ.symm) ≤ C * motionEnergy Z := by
  let M (x : Space) := |(fderiv ℝ Ψ x).det| * (‖fderiv ℝ Ψ.symm (Ψ x)‖^2 + 1)
  have cj := r.smooth.continuous_fderiv (by norm_num)
  have ci := (r.backward.continuous_fderiv (by norm_num)).comp Ψ.continuous
  have cd : Continuous (fun x => |(fderiv ℝ Ψ x).det|) :=
    (ContinuousLinearMap.continuous_det.comp cj).abs
  have cm : Continuous M := cd.mul ((ci.norm.pow 2).add continuous_const)
  obtain ⟨C,m⟩ := c.exists_bound_of_continuousOn cm.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro Z a s
  have t := (transfer_support Ψ Z).trans (image_mono s)
  have d (x) (_ : x ∈ D) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) D x :=
    (r.smooth.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  rw [energy_on t,energy_on s,
    integral_image_eq_integral_abs_det_fderiv_smul volume c.measurableSet d Ψ.injective.injOn,
    ← integral_const_mul]
  have p := density_continuous (a.comp (r.backward.of_le (by norm_num)))
  apply setIntegral_mono_on ((cd.smul (p.comp Ψ.continuous)).continuousOn.integrableOn_compact c)
    ((continuous_const.mul (density_continuous a)).continuousOn.integrableOn_compact c) c.measurableSet
  intro x hx
  have b := (le_abs_self _).trans ((m x hx).trans (le_abs_self _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (density_nonneg Z x))
  unfold M
  rw [smul_eq_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold density
  rw [Function.comp_apply,fderiv_comp _ (a.differentiable one_ne_zero _) (r.backward.differentiable (by norm_num) _),
    Function.comp_apply,Ψ.symm_apply_apply]
  apply (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.opNorm_comp_le _ _) 2) _).trans
  nlinarith [mul_nonneg (sq_nonneg ‖fderiv ℝ Ψ.symm (Ψ x)‖) (sq_nonneg ‖Z x‖)]

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
