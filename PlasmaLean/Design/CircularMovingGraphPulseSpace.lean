/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilPulse
public import PlasmaLean.Design.CircularThermalExit
public import PlasmaLean.Design.ShapedWallSheet

/-! # Spatial dilation of Biot–Savart fields and weak equilibria -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric


open Stress CoilControl Liouville
open scoped RealInnerProductSpace


variable {L : ℝ}

theorem dilate_volume (μ : ℝ) (pl : 0 < L) (J : Space → Space) (x : Space) :
    volumeField μ (fun y => L⁻¹ • J (L⁻¹ • y)) x = volumeField μ J (L⁻¹ • x) := by
  let f := fun y => currentKernel (L⁻¹ • x) y (J y)
  have eq (y : Space) :
      currentKernel x y (L⁻¹ • J (L⁻¹ • y)) = (L^3)⁻¹ • f (L⁻¹ • y) := by
    have cr (u v : Space) : cross (L⁻¹ • u) v = L⁻¹ • cross u v := by simp [cross]
    have rc (u v : Space) : cross u (L⁻¹ • v) = L⁻¹ • cross u v := by simp [cross]
    unfold f currentKernel
    rw [← smul_sub,cr,rc,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pl).le]
    simp only [smul_smul,mul_pow,inv_pow]
    congr 1
    field_simp
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  unfold volumeField
  simp_rw [eq]
  rw [integral_smul,Measure.integral_comp_inv_smul_of_nonneg volume f pl.le,h3,
    inv_smul_smul₀ (by positivity : L^3 ≠ 0)]

theorem dilate_weak {U : Set Space} {B : Space → Space} (pl : 0 < L)
    (h : WeakSolenoidal U B) :
    WeakSolenoidal ((fun x => L • x) '' U) (fun x => B (L⁻¹ • x)) := by
  intro ψ sm cp supp
  let g := fun y : Space => ψ (L • y)
  have sg : ContDiff ℝ 1 g := sm.comp (by fun_prop : ContDiff ℝ 1 (fun x : Space => L • x))
  have sub : tsupport g ⊆ (fun x : Space => L⁻¹ • x) '' tsupport ψ := by
    apply closure_minimal _ (cp.image (by fun_prop : Continuous (fun x : Space => L⁻¹ • x))).isClosed
    exact fun y hy => ⟨L • y,subset_closure hy,inv_smul_smul₀ pl.ne' y⟩
  have kg : HasCompactSupport g :=
    (cp.image (by fun_prop : Continuous (fun x : Space => L⁻¹ • x))).of_isClosed_subset
      (isClosed_tsupport _) sub
  have su : tsupport g ⊆ U := by
    intro y hy
    obtain ⟨x,m,rfl⟩ := sub hy
    obtain ⟨w,n,rfl⟩ := supp m
    simpa only [inv_smul_smul₀ pl.ne'] using n
  obtain ⟨int,zero⟩ := h g sg kg su
  let f := fun y => fderiv ℝ g y (B y)
  have e (x : Space) : fderiv ℝ ψ x (B (L⁻¹ • x)) = L⁻¹ * f (L⁻¹ • x) := by
    have diff := ((sm.differentiable one_ne_zero (L • (L⁻¹ • x))).hasFDerivAt.comp
      (L⁻¹ • x) ((hasFDerivAt_id (𝕜 := ℝ) (L⁻¹ • x)).const_smul L))
    unfold f
    rw [show fderiv ℝ g (L⁻¹ • x) = _ from diff.fderiv]
    simp [smul_inv_smul₀ pl.ne',pl.ne']
  have h3 : Module.finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  simp_rw [e]
  refine ⟨(int.comp_smul (inv_ne_zero pl.ne')).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume f pl.le,h3,
    show (∫ y, f y) = 0 from zero,smul_zero,mul_zero]

theorem dilate_equilibrium {U : Set Space} {B : Space → Space} {μ : ℝ} {p : Space → ℝ}
    (pl : 0 < L) (h : Equilibrium U μ p B) :
    Equilibrium ((fun x => L • x) '' U) μ (fun x => p (L⁻¹ • x)) (fun x => B (L⁻¹ • x)) :=
  ⟨dilate_weak pl h.1,fun v => dilate_weak pl (h.2 v)⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
