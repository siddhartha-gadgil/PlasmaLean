/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupFree

/-! # The Fourier Maxwell evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

theorem mode_right (ξ : Space) (v : Fiber) (t : ℝ) :
    HasDerivAt (fun s => mode ξ s v) (mode ξ t (symbol ξ v)) t := by
  have d := (hasDerivAt_exp_smul_const (symbol ξ) (t:ℂ)).clm_apply (hasDerivAt_const _ v)
  rw [map_zero,add_zero] at d
  have h := (d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
  simp at h
  exact h

theorem mode_bound (ξ : Space) (v : Fiber) (t h : ℝ) (ph : h ≠ 0) :
    ‖h⁻¹ • (mode ξ (t+h) v - mode ξ t v)‖ ≤ ‖symbol ξ v‖ := by
  have a := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (mode_right ξ v s).hasDerivWithinAt)
    (fun s _ => (mode_norm ξ (symbol ξ v) s).le) (mem_univ t) (mem_univ (t+h))
  rw [add_sub_cancel_left] at a
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr ph),mul_comm]
  exact a

theorem slope_mode (t : ℝ) (ξ : Space) (u : Fiber) :
    Tendsto (fun h : ℝ => h⁻¹ • (mode ξ (t+h) u - mode ξ t u))
      (𝓝[≠] 0) (𝓝 (mode ξ t (symbol ξ u))) := by
  have a := mode_right ξ u t
  rw [hasDerivAt_iff_tendsto_slope_zero] at a
  exact a

theorem act_deriv {u v : State} (eq : ∀ᵐ ξ, v ξ = symbol ξ (u ξ)) (t : ℝ) :
    HasDerivAt (fun s => act s u) (act t v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine l2lim (f := fun h ξ => h⁻¹ • (mode ξ (t+h) (u ξ)-mode ξ t (u ξ)))
    ?_ ?_ ((sq_int v).const_mul 4) ?_
  · filter_upwards with h
    filter_upwards [Lp.coeFn_smul h⁻¹ (act (t+h) u-act t u),
      Lp.coeFn_sub (act (t+h) u) (act t u),act_ae (t+h) u,act_ae t u] with ξ a b c d
    rw [a,Pi.smul_apply,b,Pi.sub_apply,c,d]
  · filter_upwards [act_ae t v,eq] with ξ a b
    rw [a,b]
    exact slope_mode t ξ (u ξ)
  filter_upwards [self_mem_nhdsWithin] with h ph
  filter_upwards [act_ae t v,eq] with ξ a b
  rw [a,b]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  rw [mode_norm]
  exact (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (mode_bound ξ (u ξ) t h ph) _) 2).trans_eq (by ring)

/-- The Fourier graph of the curl block. -/
def Graph (u v : State) : Prop :=
  ∀ᵐ ξ, fourier v ξ = symbol ξ (fourier u ξ)

theorem Graph.derivative {u v : State} (e : Graph u v) (t : ℝ) :
    HasDerivAt (fun s => free s u) (free t v) t :=
  ((fourier.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (act_deriv e t))

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
