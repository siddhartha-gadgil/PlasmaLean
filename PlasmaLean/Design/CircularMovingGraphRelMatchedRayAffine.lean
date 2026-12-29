/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRaySupport

/-! # The scalar endpoint kernel reproduces affine tests -/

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


variable {ψ : Space → ℝ}

theorem off_scalar (y : Space) {b : Space} (h : b ∉ tsupport ψ) :
    scalar ψ y b = 0 := by
  simp [scalar,image_eq_zero_of_notMem_tsupport h,fderiv_of_notMem_tsupport ℝ h]

theorem scalar_moment_integrable (a : Anchor ψ) (y : Space) :
    Integrable (fun b => (-scalar ψ y b) • b) :=
  ((smooth_scalar a.smooth y).continuous.neg.smul
    continuous_id).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish a.compact.isCompact (fun b hb => by simp [off_scalar y hb]))

theorem div_test (a : Anchor ψ) (y b : Space) (T : Space →L[ℝ] ℝ) :
    fieldDiv (fun x => (T x * ψ x) • (y-x)) b =
      T y * ψ b - (-scalar ψ y b) * T b := by
  have d := T.hasFDerivAt.mul (a.smooth.differentiable (by simp) b).hasFDerivAt
  have e : HasFDerivAt (fun x => T x * ψ x) _ b := d
  have q := split_div (differentiableAt_const (𝕜 := ℝ) (0:ℝ)) e.differentiableAt (0:Space) y
  simp only [zero_smul,zero_add,map_zero] at q
  rw [q,e.fderiv]
  simp [scalar]
  ring

/-- The reproducing density may be signed. All its mass can be
placed in an arbitrarily small ball even for a remote load point. -/
theorem scalar_moment (a : Anchor ψ) (y : Space) :
    ∫ b, (-scalar ψ y b) • b = y := by
  apply ext_inner_left ℝ
  intro v
  let T : Space →L[ℝ] ℝ := innerSL ℝ v
  change T (∫ b, (-scalar ψ y b) • b) = T y
  rw [← T.integral_comp_comm (scalar_moment_integrable a y)]
  let F := fun x => (T x * ψ x) • (y-x)
  have d : ContDiff ℝ 1 F :=
    (T.contDiff.mul (a.smooth.of_le (by simp))).smul (contDiff_const.sub contDiff_id)
  have c : HasCompactSupport F := hasCompactSupport_of_vanish a.compact.isCompact fun x hx =>
    by simp [F,image_eq_zero_of_notMem_tsupport hx]
  have r := integral_fieldDiv_eq_zero d c
  have k (b : Space) : fieldDiv F b = T y * ψ b - T ((-scalar ψ y b) • b) := by
    unfold F
    rw [div_test a,map_smul,smul_eq_mul]
  simp_rw [k] at r
  rw [integral_sub (a.integrable.const_mul _)
    (T.integrable_comp (scalar_moment_integrable a y)),integral_const_mul,
    a.unit_mass,mul_one] at r
  exact (sub_eq_zero.mp r).symm

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
