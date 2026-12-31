/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEntropy

/-! # The radial derivative and its explicit pointwise majorant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

theorem kernel_jet (r : ℝ) (z : Space) :
    fderiv ℝ (Mollifier.density r) z =
      (-(2/r^2 * (Mollifier.height r z)⁻¹ ^ 2 * Mollifier.density r z)) • innerSL ℝ z := by
  have h : HasFDerivAt (Mollifier.height r)
      ( -((r^2)⁻¹ • (2 • innerSL ℝ z))) z := by
    convert (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (r^2)⁻¹).const_sub 1)
      using 1
    ext x
    rw [Mollifier.height,div_pow,div_eq_inv_mul]
  have g := ((expNegInvGlue.hasDerivAt _).comp_hasFDerivAt z h).const_mul
    (Mollifier.factor/r^3)
  change fderiv ℝ (fun y => Mollifier.factor/r^3 * (expNegInvGlue ∘ Mollifier.height r) y) z = _
  rw [g.fderiv]
  unfold Mollifier.density
  module

theorem kernel_jet_zero (pr : 0 < r) {z : Space} (e : r ≤ ‖z‖) :
    fderiv ℝ (Mollifier.density r) z = 0 := by
  rw [kernel_jet,Mollifier.zero pr e,mul_zero,neg_zero,zero_smul]

theorem kernel_jet_cost (pr : 0 < r) {z : Space} (e : ‖z‖ < r) :
    r * ‖fderiv ℝ (Mollifier.density r) z‖ ≤
      2 * (Mollifier.height r z)⁻¹ ^ 2 * Mollifier.density r z := by
  have d := Mollifier.nonneg pr z
  have g : 0 ≤ 2/r^2 * (Mollifier.height r z)⁻¹ ^ 2 * Mollifier.density r z := by positivity
  rw [kernel_jet,norm_smul,norm_neg,Real.norm_of_nonneg g,innerSL_apply_norm]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e.le g) pr.le)
  exact le_of_eq (by field_simp)

theorem kernel_major (pr : 0 < r) {A : ℝ} (a : 1 ≤ A)
    {z : Space} (e : ‖z‖ < r) :
    r * ‖fderiv ℝ (Mollifier.density r) z‖ ≤
      2 * (A^2 - 2*A) * Mollifier.density r z +
      (4*A * Real.exp (-A) * (Mollifier.factor/r^3)) := by
  have p := (height_pos pr).mpr e
  have m : 1 ≤ (Mollifier.height r z)⁻¹ := by
    rw [one_le_inv₀ p,Mollifier.height]
    exact sub_le_self _ (sq_nonneg _)
  refine (kernel_jet_cost pr e).trans ?_
  have f := factor_pos
  have k := mul_le_mul_of_nonneg_left (support_log a m)
    (show 0 ≤ 2 * (Mollifier.factor/r^3) from by positivity)
  rw [Mollifier.density,expNegInvGlue,ite_eq_right p.not_ge]
  linarith only [k]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
