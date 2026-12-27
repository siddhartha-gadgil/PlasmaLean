/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallTaylorExact

/-! # Material energy on a straight deformation path -/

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


namespace WallPath

variable {V B : Space → Space} {D : Set Space}

/-- The quadratic coefficient of the full magnetic and adiabatic material
energy, including the zero-pressure vacuum competitor. -/
theorem material_limit (cv : ContDiff ℝ 2 V) (cp : IsCompact (closure D))
    (md : MeasurableSet D) (cb : ContinuousOn B (closure D)) (p : ℝ) {γ : ℝ} (hg : 1 < γ) :
    Tendsto (fun r => ((∫ x in D, material V B p γ r x) - (∫ x in D, material V B p γ 0 x) -
      2*r*(∫ x in D, first V B p x))/r^2) (𝓝[≠] 0)
      (𝓝 ((∫ x in D, second V B p x) + γ*p*(∫ x in D, (fieldDiv V x)^2))) := by
  have ad := plasma_adiabatic cp subset_closure md (pathJac V)
    (fun _ _ => (pathJac_smooth cv).contDiffAt) (fun x _ => pathJac_zero V x) hg p
  simp_rw [pathJac_rate] at ad
  have m := (rest_limit cv cp md cb p).mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have e := m.add (ad.const_mul 2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at e
  apply e.congr'
  filter_upwards [(rest_integral cv cp md cb p γ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hn
  have nz : r ≠ 0 := hn
  rw [hr]
  field_simp
  ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) (t : X)

theorem jac_path (cv : ContDiff ℝ 2 (F t)) (r : ℝ) (x : Space) :
    jac F (r • t) x = ContinuousLinearMap.id ℝ Space + r • fderiv ℝ (F t) x := by
  have d := cv.differentiable (by norm_num) x
  rw [jac,map_smul]
  change fderiv ℝ (id + r • F t) x = _
  rw [fderiv_add differentiableAt_id (d.const_smul r),fderiv_id,fderiv_const_smul d]

theorem flux_material (cv : ContDiff ℝ 2 (F t)) (r γ : ℝ)
    {W : ShellL2 D →L[ℝ] ShellL2 D} (wt : WallVacuum.FluxWeight F (r • t) D W)
    (b : MemLp B 2 (volume.restrict D)) :
    ⟪W (b.toLp B),b.toLp B⟫ = ∫ x in D, material (F t) B 0 γ r x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wt (b.toLp B),b.coeFn_toLp] with x hw hb
  rw [hw,hb,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq,jac_path F t cv,material,pathJac]
  simp [div_eq_mul_inv,mul_comm]

end WallPath

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
