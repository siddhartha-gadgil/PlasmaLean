/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleValues
public import PlasmaLean.Design.CircularStackReciprocalDipole

/-! # Orientations and the normalization of the Newtonian dipole -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

/-- Green kernel for the negative Laplacian in three dimensions. -/
def green (x y : Space) := 1 / (4 * π * ‖x - y‖)

/-- The gradient in the observation variable of the directional derivative
in the source variable. -/
def moment (y d : Space) : Space → Space :=
  gradient (fun x => ⟪d, gradient (green x) y⟫)

theorem green_direction {x y : Space} (ne : x ≠ y) (d : Space) :
    ⟪d, gradient (green x) y⟫ = (4 * π)⁻¹ * ⟪inverseCube (x-y), d⟫ := by
  have hr := sub_ne_zero.mpr ne
  have hn := norm_ne_zero_iff.mpr hr
  have der := (hasDerivAt_inv hn).comp_hasFDerivAt _ (norm_differentiable hr).hasFDerivAt
  have dx := (der.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)).const_mul (4*π)⁻¹
  simp only [Function.comp_apply] at dx
  have e : green x = fun z => (4 * π)⁻¹ * (‖x - z‖)⁻¹ := by
    ext z
    simp only [green,one_div,mul_inv]
  rw [real_inner_comm,inner_gradient_left,e,dx.fderiv]
  change (4 * π)⁻¹ * ((-(‖x-y‖^2)⁻¹) *
    fderiv ℝ (fun z : Space => ‖z‖) (x-y) (-d)) = _
  rw [fderiv_norm_apply hr,inner_neg_right,inverseCube,real_inner_smul_left]
  field_simp

/-- In the orientation with positive basis (u,v), the area-normalized
unit filament limit has the minus sign for this choice of Green kernel. -/
theorem normalization {x y : Space} (ne : x ≠ y) (u v : Space) (μ a : ℝ) :
    (-μ) • moment y (a • cross u v) x = (a / π) • dipole μ y u v x := by
  have e : (fun z => ⟪a • cross u v, gradient (green z) y⟫) =ᶠ[𝓝 x]
      fun z => a * dipolePotential (-(π⁻¹)) y u v z := by
    filter_upwards [isOpen_ne_fun continuous_id (continuous_const (y := y)) |>.mem_nhds ne]
      with z h
    change z ≠ y at h
    rw [green_direction h,dipolePotential,real_inner_smul_right]
    ring
  apply ext_inner_right ℝ
  intro w
  rw [real_inner_smul_left,moment,inner_gradient_left,e.fderiv_eq,
    fderiv_const_mul ((dipole_regular _ _ _ _ ne).differentiableAt one_ne_zero),
    smul_apply,smul_eq_mul,dipole_gradient _ _ _ _ ne,
    dipole_value _ _ _ _ ne,dipole_value _ _ _ _ ne]
  simp only [real_inner_smul_left]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
