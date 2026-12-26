/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphExteriorAverage
public import PlasmaLean.Design.CircularStackLongitudeDecay
public import Mathlib.Analysis.Calculus.FDeriv.Norm

/-! # Limits of finite-energy exterior harmonic potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth



open Metric
variable {U : Set Space} {W : Space → Space} {R : ℝ}


private def stretch (x : Space) := ‖x‖ • x

private theorem stretch_norm (x : Space) : ‖stretch x‖ = ‖x‖^2 := by
  simp [stretch,norm_smul,sq]

private theorem stretch_deriv {x : Space} (px : 0 < ‖x‖) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt stretch D x ∧ ‖D‖ ≤ 2*‖x‖ := by
  have d : DifferentiableAt ℝ (fun z : Space => ‖z‖) x :=
    (differentiableAt_id.norm ℝ (norm_pos_iff.mp px))
  have a := d.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  refine ⟨_,a,(norm_add_le _ _).trans ?_⟩
  have b : ‖(fderiv ℝ (fun z : Space => ‖z‖) x).smulRight x‖ ≤ ‖x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    rw [ContinuousLinearMap.smulRight_apply,norm_smul,mul_comm]
    have h := (fderiv ℝ (fun z : Space => ‖z‖) x).le_opNorm y
    rw [norm_fderiv_norm d,one_mul] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  rw [two_mul]
  exact add_le_add (by simp [norm_smul]) b

private def unstretch (x : Space) := (√‖x‖)⁻¹ • x

private theorem unstretch_norm (x : Space) : ‖unstretch x‖ = √‖x‖ := by
  rw [unstretch,norm_smul,norm_inv,Real.norm_of_nonneg (sqrt_nonneg _)]
  by_cases h : x = 0
  · simp [h]
  have p := sqrt_pos.mpr (norm_pos_iff.mpr h)
  field_simp
  exact (Real.sq_sqrt (norm_nonneg _)).symm

private theorem unstretch_top : Tendsto unstretch (cocompact Space) (cocompact Space) := by
  rw [← cobounded_eq_cocompact (α := Space),← tendsto_norm_atTop_iff_cobounded]
  simp only [unstretch_norm]
  exact Real.tendsto_sqrt_atTop.comp tendsto_norm_cobounded_atTop

/-- Quadratic radial reparametrization reduces the inverse volume estimate
to an inverse square bound on the transformed potential gradient. -/
theorem exterior_limit (mu : MeasurableSet U) (v : gradientSpace U)
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    (cw : Continuous W) (ae : W =ᵐ[volume.restrict U] v.val)
    (pR : 0 < R) (sub : {x : Space | R < ‖x‖} ⊆ U) {u : Space → ℝ}
    (du : ∀ x, R < ‖x‖ → HasFDerivAt u (innerSL ℝ (W x)) x) :
    ∃ a, Tendsto u (cocompact Space) (𝓝 a) := by
  obtain ⟨C,pC,bd⟩ := exterior_square mu v div cw ae pR sub
  let f := u ∘ stretch
  have data (x : Space) (hx : √(2*R) < ‖x‖) :
      HasFDerivAt f (innerSL ℝ (gradient f x)) x ∧ ‖gradient f x‖ ≤ 2*√C / ‖x‖^2 := by
    have px := (sqrt_nonneg _).trans_lt hx
    have far : 2*R < ‖stretch x‖ := by
      rw [stretch_norm]
      nlinarith [Real.sq_sqrt (show 0 ≤ 2*R by positivity),sqrt_nonneg (2*R)]
    obtain ⟨D,dD,bD⟩ := stretch_deriv px
    have d : HasFDerivAt f ((innerSL ℝ (W (stretch x))).comp D) x :=
      (du _ (by linarith : R < ‖stretch x‖)).comp x dD
    refine ⟨?_,?_⟩
    · rw [d.hasGradientAt.gradient]
      exact d.hasGradientAt.hasFDerivAt
    rw [d.hasGradientAt.gradient,LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have norm : ‖innerSL ℝ (W (stretch x))‖ = ‖W (stretch x)‖ :=
      (InnerProductSpace.toDual ℝ Space).norm_map _
    rw [norm]
    refine (mul_le_mul_of_nonneg_left bD (norm_nonneg _)).trans ?_
    have b := bd _ far
    rw [stretch_norm] at b
    have s : ‖W (stretch x)‖ * ‖x‖^3 ≤ √C := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [Real.sq_sqrt pC.le]
      convert b using 1
      ring
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨a,lim⟩ := ExteriorDecay.at_infinity (by positivity : 0 < √(2*R))
    (by positivity : 0 < 2*√C) (fun x hx => (data x hx).1) (fun x hx => (data x hx).2)
  refine ⟨a,(lim.comp unstretch_top).congr' ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop (eventually_gt_atTop 0)] with x hx
  change u (stretch (unstretch x)) = u x
  rw [stretch,unstretch_norm,unstretch,smul_smul,mul_inv_cancel₀ (sqrt_pos.mpr hx).ne',one_smul]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
