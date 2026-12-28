/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionSupport

/-! # Sharp kinetic action on the causal cone -/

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
open scoped ContDiff ENNReal

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


/-- A quotient convention that gives zero in a vacuum. -/
def barycentre (r : ℝ) (v : Space) := r⁻¹ • v

variable {r h : ℝ} {v : Space}

theorem causal_mass (e : ‖v‖ ≤ SI.light*r) : 0 ≤ r :=
  nonneg_of_mul_nonneg_right ((norm_nonneg _).trans e) light_pos

theorem causal_factor (e : ‖v‖ ≤ SI.light*r) :
    r • barycentre r v = v ∧ ‖barycentre r v‖ ≤ SI.light := by
  rcases (causal_mass e).eq_or_lt with a|a
  · subst r
    rw [mul_zero] at e
    have e := norm_eq_zero.mp (le_antisymm e (norm_nonneg v))
    simp only [e,barycentre,smul_zero,norm_zero,true_and]
    exact light_pos.le
  refine ⟨smul_inv_smul₀ a.ne' _,?_⟩
  rw [barycentre,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr a.le),inv_mul_le_iff₀ a,mul_comm]
  exact e

theorem affine_factor (e : ‖v‖ ≤ SI.light*r) (p : Space) :
    affine (r,v) p = (‖barycentre r v‖^2 - SI.light^2)*r - ‖p-barycentre r v‖^2*r := by
  have a : ⟪p,v⟫ = r * ⟪p,barycentre r v⟫ := by
    rw [← real_inner_smul_right,(causal_factor e).1]
  simp only [affine,a,norm_sub_sq_real]
  ring

theorem residual_exact (e : ‖v‖ ≤ SI.light*r) :
    residual (r,v) = (‖barycentre r v‖^2 - SI.light^2)*r := by
  apply le_antisymm
  · obtain ⟨p,_,k,_⟩ := maximum (r,v)
    rw [k,affine_factor e]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) (causal_mass e))
  have k := affine_le (r,v) (causal_factor e).2
  simpa [affine_factor e] using k

theorem residual_nonpos (e : ‖v‖ ≤ SI.light*r) : residual (r,v) ≤ 0 := by
  rw [residual_exact e]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (causal_factor e).2 _)) (causal_mass e)

/-- A shorter active time can only increase the energy needed for
a given displacement. This estimate also covers a zero lifetime. -/
theorem residual_bound (e : ‖v‖ ≤ SI.light*h) (m : r ≤ h) :
    ‖barycentre h v‖^2*h - SI.light^2*r ≤ residual (r,v) := by
  have z := affine_factor e (barycentre h v)
  rw [sub_self,norm_zero] at z
  have f := affine_le (r,v) (causal_factor e).2
  unfold affine at z f
  dsimp only at z f
  linarith only [z,f,mul_le_mul_of_nonneg_left m (sq_nonneg ‖barycentre h v‖)]

theorem before_nonpos (a : Before x y) : residual (y-x) ≤ 0 := by
  apply residual_nonpos (r:=y.1-x.1) (v:=y.2-x.2)
  rw [← dist_eq_norm,dist_comm]
  exact a

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
