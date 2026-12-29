/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCoefficients

public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSphere

/-! # Positive normal speed at a fixed velocity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open MaxwellGroup.Kirchhoff

def outward (n v : Space) := max ⟪n,v⟫ 0

theorem outward_le {n : Space} (p : ‖n‖ = 1) (v : Space) : outward n v ≤ ‖v‖ :=
  max_le ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq
    (by rw [p,one_mul]))) (norm_nonneg _)

theorem both_parts (n v : Space) :
    outward n v + outward (-n) v = |⟪v,n⟫| := by
  rw [outward,outward,inner_neg_left,real_inner_comm n v]
  rcases le_total 0 ⟪n,v⟫ with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]

theorem sphere_speed (v : Space) :
    (∫ n : Ray, outward n v ∂sphereLaw) = π * ‖v‖ := by
  by_cases z : v = 0
  · simp [z,outward]
  have p := norm_pos_iff.mpr z
  have u : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne']
  have i : Integrable (fun n : Ray => outward n v) sphereLaw := by
    apply Integrable.of_bound (by unfold outward; fun_prop) ‖v‖
    filter_upwards with n
    rw [Real.norm_of_nonneg (show 0 ≤ outward n v from le_max_right _ _)]
    exact outward_le (by simp) _
  have t := Prompt.antipodal i
  change (∫ n : Ray, outward n v + outward (-(n:Space)) v ∂sphereLaw) = _ at t
  simp only [both_parts] at t
  have h := Prompt.speed u
  simp only [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr p),integral_const_mul] at h
  rw [← div_eq_inv_mul,div_eq_iff p.ne'] at h
  linarith only [h,t]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
