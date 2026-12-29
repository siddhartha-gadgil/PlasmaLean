/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayForce

/-! # Both endpoint values of the local primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {ψ : Space → ℝ} {f : Space → Space}

theorem Anchor.integrable (a : Anchor ψ) :
    Integrable ψ := a.smooth.continuous.integrable_of_hasCompactSupport a.compact

theorem scalar_integral (a : Anchor ψ) (z : Space) :
    ∫ b, scalar ψ z b = -1 := by
  let V := fun b => ψ b • (z-b)
  have c : ContDiff ℝ 1 V :=
    (a.smooth.of_le (by simp)).smul (contDiff_const.sub contDiff_id)
  have k : HasCompactSupport V :=
    hasCompactSupport_of_vanish a.compact.isCompact fun b hb =>
      by simp [V,image_eq_zero_of_notMem_tsupport hb]
  have e (b : Space) : fieldDiv V b = scalar ψ z b + ψ b := by
    have q := split_div (differentiableAt_const (𝕜 := ℝ) (0:ℝ))
      (a.smooth.differentiable (by simp) b) (0:Space) z
    simp only [zero_smul,zero_add,map_zero] at q
    unfold V
    rw [q,scalar]
    ring
  have i : Integrable (scalar ψ z) :=
    (smooth_scalar a.smooth z).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish a.compact.isCompact fun b hb => by
        simp [scalar,image_eq_zero_of_notMem_tsupport hb,fderiv_of_notMem_tsupport ℝ hb])
  have r := integral_fieldDiv_eq_zero c k
  simp_rw [e] at r
  rw [integral_add i a.integrable,a.unit_mass] at r
  linarith

theorem end_value (a : Anchor ψ) (f : Space → Space) (v z : Space) :
    mix (potential ψ f v) (1,z) = -⟪f z,v⟫ := by
  rw [from_end]
  unfold potential
  rw [integral_mul_const,scalar_integral a,neg_one_mul]

theorem start_value (ψ : Space → ℝ) (h : Balanced f) (v z : Space) :
    mix (potential ψ f v) (0,z) = fderiv ℝ ψ z (moment f v) := by
  let D := fderiv ℝ ψ z
  have e (y : Space) : potential ψ f v z y =
      D (⟪f y,v⟫ • y) - (D z + 4 * ψ z) * ⟪v,f y⟫ := by
    unfold potential scalar D
    rw [map_sub,map_smul,smul_eq_mul,real_inner_comm v (f y)]
    ring
  rw [from_start]
  simp_rw [e]
  rw [integral_sub (D.integrable_comp (h.moment_integrable v))
    ((h.integrable.const_inner (𝕜 := ℝ) v).const_mul _),
    D.integral_comp_comm (h.moment_integrable v),integral_const_mul,integral_inner h.integrable,
    h.force,inner_zero_right,mul_zero,sub_zero]
  rfl

/-- The first-moment term removes the contribution at the start.
The sign is chosen so that the stress cancels the applied force. -/
def correction (ψ : Space → ℝ) (f : Space → Space) (v z : Space) :=
  ψ z • moment f v + sweep (tensor ψ f v) z

theorem correction_smooth (a : Anchor ψ) (h : Balanced f) (v : Space) :
    ContDiff ℝ ∞ (correction ψ f v) :=
  (a.smooth.smul contDiff_const).add (tensor_local a h v).sweep_smooth

theorem correction_div (a : Anchor ψ) (h : Balanced f) (v z : Space) :
    fieldDiv (correction ψ f v) z = -⟪f z,v⟫ := by
  have d := tensor_local a h v
  have L : DifferentiableAt ℝ (fun x => ψ x • moment f v) z :=
    (a.smooth.differentiable (by simp) z).smul (differentiableAt_const _)
  have R := d.sweep_smooth.differentiable (by simp) z
  have t : fieldDiv (fun _ => moment f v) z = 0 := by simp [fieldDiv, divOp]
  have e : fieldDiv (correction ψ f v) z =
      fieldDiv (fun x => ψ x • moment f v) z + fieldDiv (sweep (tensor ψ f v)) z := by
    unfold correction
    rw [fieldDiv,fderiv_fun_add L R,fieldDiv,fieldDiv]
    simp [divOp,Finset.sum_add_distrib]
  rw [e,fieldDiv_smul (a.smooth.differentiable (by simp) z) (differentiableAt_const _),t,
    sweep_div d (potential_local a h v) (tensor_paired a f v),end_value a,start_value ψ h]
  unfold along
  ring

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
