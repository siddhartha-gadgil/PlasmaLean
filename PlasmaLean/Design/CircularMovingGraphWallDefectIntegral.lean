/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallDefectRate

/-! # Second-order vacuum defect on the displaced shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallVacuum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) {L : Set Space} (t : X)
    {B H : Space → Space} {D Ω P : Set Space}

theorem defect_integral (md : MeasurableSet D) {Φ : Space ≃ₜ Space}
    (eq : ∀ x, Φ x = move F t x) (c : ContDiff ℝ 2 Φ)
    (reg : ∀ x, (jac F t x).IsInvertible ∧ 0 < (jac F t x).det)
    {W : ShellL2 D →L[ℝ] ShellL2 D} (wt : FluxWeight F t D W)
    {p : ShellL2 D} (hp : ⇑p =ᵐ[volume.restrict D] fluxPull (move F t) B)
    (u : ShellL2 D) :
    (∫ y in Φ '' D, ‖pushField Φ u y - B y‖^2) = ⟪W (u-p),u-p⟫ := by
  have der (x) (_ : x ∈ D) :=
    (c.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md der Φ.injective.injOn,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wt (u-p),Lp.coeFn_sub u p,hp] with x hw h hp
  obtain ⟨inv,pos⟩ := reg x
  let J := jac F t x
  change 0 < J.det at pos
  have dj : fderiv ℝ Φ x = J := by rw [funext eq]; rfl
  have pp : J (p x) = J.det • B (Φ x) := by
    rw [hp,eq,fluxPull,map_smul]
    exact congrArg (fun y => J.det • y) (inv.self_apply_inverse _)
  have point : pushField Φ u (Φ x) - B (Φ x) = J.det⁻¹ • J ((u-p : ShellL2 D) x) := by
    simp only [pushField,Φ.symm_apply_apply,dj,abs_of_pos pos,h,Pi.sub_apply,map_sub,pp,
      smul_sub,inv_smul_smul₀ pos.ne']
  rw [point,hw,dj,abs_of_pos pos,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
    real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq,
    smul_eq_mul]
  change J.det * _ = J.det⁻¹ * ‖J _‖^2
  field_simp

theorem squared_limit {u : ℝ → ShellL2 D} {q : ShellL2 D}
    {W : ℝ → ShellL2 D →L[ℝ] ShellL2 D} (cw : Tendsto W (𝓝 0) (𝓝 (ContinuousLinearMap.id ℝ _)))
    (zero : u 0 = 0) (a : HasDerivAt u q 0) :
    Tendsto (fun r => ⟪W r (u r),u r⟫ / r^2) (𝓝[≠] 0) (𝓝 (‖q‖^2)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp a
  simp only [zero_add,zero,sub_zero] at h
  have app : Continuous (fun p : (ShellL2 D →L[ℝ] ShellL2 D) × ShellL2 D => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have res := ((app.tendsto _).comp ((cw.mono_left nhdsWithin_le_nhds).prodMk_nhds h)).inner (𝕜 := ℝ) h
  simp only [Function.comp_def,ContinuousLinearMap.id_apply,map_smul,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq] at res
  apply res.congr'
  filter_upwards with r
  rw [← mul_assoc,← sq,inv_pow,div_eq_mul_inv,mul_comm]

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
