/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FiniteDimension
public import PlasmaLean.Design.CircularMovingGraphRelCollisionDaughter

/-! # Uniform lower Jacobian for both physical product maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

open scoped Topology ContDiff

variable {W e : ℝ} {w P : Space}

/-- Smoothness of the fixed-center nonlinear correction. -/
theorem correction_smooth (m : M ≤ W) (w : Space) :
    ContDiff ℝ ∞ (correction W w) := by
  have q := M_pos.trans_le m
  have a : ContDiff ℝ ∞ (H W) := smooth_H contDiff_const contDiff_id (fun _ => q)
  have l : ContDiff ℝ ∞ (longitudinal W w) :=
    (contDiff_id.inner ℝ contDiff_const).div (a.add contDiff_const)
      (fun v => (add_pos (H_pos q v) q).ne')
  exact (l.div contDiff_const (fun _ => q.ne')).smul contDiff_id

/-- The product map is smooth on the entire space of total momenta. -/
theorem daughter_smooth (m : M ≤ W) (e : ℝ) (w : Space) :
    ContDiff ℝ ∞ (daughter W e w) :=
  have a : ContDiff ℝ ∞ (fun x : Space => (e/W) • x) :=
    (contDiff_const (c := e/W)).smul contDiff_id
  contDiff_const.add (a.add (correction_smooth m w))

/-- The uniformly small nonlinear correction has derivative norm at most 0.0015. -/
theorem correction_derivative (m : M ≤ W) (k : ‖w‖ ≤ 164000) (p : ‖P‖ < 62000) :
    ‖fderiv ℝ (correction W w) P‖ ≤ 0.0015 := by
  have u : {x : Space | ‖x‖ ≤ 62000} ∈ 𝓝 P :=
    Filter.mem_of_superset (continuous_norm.continuousAt.eventually (gt_mem_nhds p))
      (fun _ h => le_of_lt h)
  have l : LipschitzOnWith ⟨0.0015,by norm_num⟩ (correction W w) {x | ‖x‖ ≤ 62000} :=
    lipschitzOnWith_iff_norm_sub_le.mpr (fun _ a _ b => correction_lipschitz m k a b)
  exact norm_fderiv_le_of_lipschitzOn ℝ u l

/-- All directions of the derivative are uniformly expanded by at least the lower
factor. The estimate only uses the size of the nonlinear correction. -/
theorem derivative_lower (m : M ≤ W) (k : ‖w‖ ≤ 164000) (s : 0.2 ≤ e/W)
    (p : ‖P‖ < 62000) (v : Space) :
    0.1985*‖v‖ ≤ ‖fderiv ℝ (daughter W e w) P v‖ := by
  let F := fderiv ℝ (correction W w) P
  have l : ‖F v‖ ≤ 0.0015*‖v‖ := F.le_of_opNorm_le (correction_derivative m k p) v
  have a : DifferentiableAt ℝ (id : Space → Space) P := differentiableAt_id
  have b := (correction_smooth m w).differentiable (by simp) P
  change _ ≤ ‖fderiv ℝ (fun x => w + ((e/W) • (id : Space → Space) + correction W w) x) P v‖
  rw [fderiv_const_add,fderiv_add (a.const_smul _) b,fderiv_const_smul a,fderiv_id]
  change _ ≤ ‖(e/W) • v + F v‖
  have z := norm_sub_le ((e/W) • v + F v) (F v)
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg
    (by linarith only [s] : 0 ≤ e/W)] at z
  linarith only [l,z,mul_le_mul_of_nonneg_right s (norm_nonneg v)]

/-- Apply the Tau Ceti inverse operator-norm determinant bound in dimension three. -/
theorem det_lower {F : Space →L[ℝ] Space}
    (bound : ∀ v, 0.1985*‖v‖ ≤ ‖F v‖) : 0.1985^3 ≤ |F.det| := by
  have inj : Function.Injective F.toLinearMap := by
    intro v u e
    change F v = F u at e
    have r := bound (v-u)
    rw [map_sub,e,sub_self,norm_zero] at r
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [r,norm_nonneg (v-u)]))
  let j := ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  let G := j.symm.toContinuousLinearMap
  have inv : G.comp F = ContinuousLinearMap.id ℝ Space := by
    ext v : 1
    exact j.symm_apply_apply v
  have b : ‖G‖ ≤ (0.1985:ℝ)⁻¹ := by
    apply G.opNorm_le_bound (by norm_num)
    intro v
    have r := bound (G v)
    rw [show F (G v) = v from j.apply_symm_apply v] at r
    exact (le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 0.1985)).mpr r
  have l := ContinuousLinearMap.inv_pow_le_abs_det_of_comp_eq_id inv b
  rwa [show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin,inv_pow,inv_inv] at l

/-- Uniform positive lower bound on the absolute product Jacobian. -/
theorem daughter_jacobian (m : M ≤ W) (k : ‖w‖ ≤ 164000) (s : 0.2 ≤ e/W)
    (p : ‖P‖ < 62000) : 0.1985^3 ≤ |(fderiv ℝ (daughter W e w) P).det| :=
  det_lower (derivative_lower m k s p)

/-- The properties of a daughter momentum map required for a change of variables
in P, with the incident center momentum and emission direction fixed. -/
structure RegularProduct (F : Space → Space) (p y : Space) : Prop where
  interior : ‖p‖ < 62000
  value : F p = y
  smooth : ContDiff ℝ ∞ F
  unique : InjOn F {x | ‖x‖ ≤ 62000}
  jacobian : ∀ x, ‖x‖ < 62000 → 0.1985^3 ≤ |(fderiv ℝ F x).det|

/-- The hypotheses of the regularity estimate follow from the actual event windows
for both outgoing species at once. -/
theorem Incident.products_regular (i : Incident) (a : i.Accepted) {dir : Space} (u : ‖dir‖ = 1) :
    RegularProduct (daughter i.W (h i.W) (i.w dir)) i.P (i.alpha dir) ∧
    RegularProduct (daughter i.W (i.W-h i.W) (-i.w dir)) i.P (i.neutron dir) := by
  have p : 0.2 ≤ h i.W/i.W := by linarith only [(i.alpha_share a).1]
  have q : 0.2 ≤ (i.W-h i.W)/i.W := by
    rw [sub_div,div_self i.W_pos.ne']
    linarith only [(i.alpha_share a).2]
  have r : ‖i.w dir‖ ≤ 164000 := (i.w_norm u).trans_le (i.center_momentum a).2.le
  have s : ‖-i.w dir‖ ≤ 164000 := by rwa [norm_neg]
  exact ⟨⟨i.momentum_cap,i.frame.daughter_eq _ _,daughter_smooth i.W_lower _ _,
    daughter_inj i.W_lower r p,fun _ b => daughter_jacobian i.W_lower r p b⟩,
    ⟨i.momentum_cap,i.frame.daughter_eq _ _,daughter_smooth i.W_lower _ _,
    daughter_inj i.W_lower s q,fun _ b => daughter_jacobian i.W_lower s q b⟩⟩

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
