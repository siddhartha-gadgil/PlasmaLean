/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionSmooth

/-! # Directional derivatives of a compensated action test -/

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


variable {f : Fee} {g : ℝ × Space → ℝ}

theorem feeDirection (c : ContDiff ℝ ∞ g)
    (h : ∀ x y : ℝ × Space, 0 ≤ x.1 → Before x y → g x ≤ g y + expense f x y) :
    Directional f g := by
  intro t ht x r v e
  let z := (t,x)
  let F (u : ℝ) := z + u • (r,v)
  have a : HasDerivAt F (r,v) 0 := by
    simpa only [F,id_eq,one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (r,v)).const_add z)
  have b := (HasFDerivAt.comp_hasDerivAt (l:=g) 0
    (c.differentiable (by simp) (F 0)).hasFDerivAt a).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (⟪f.field.v x,v⟫ + f.rate*residual (r,v)))
  have k : 0 ≤ fderiv ℝ g (F 0) (r,v) + 1*(⟪f.field.v x,v⟫ + f.rate*residual (r,v)) := by
    apply ge_of_tendsto b.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with u hu
    have j : 0 < u := hu
    apply smul_nonneg (inv_nonneg.mpr j.le)
    apply sub_nonneg.mpr
    have m : Before z (F u) := by
      change dist x (x+u • v) ≤ SI.light*((t+u*r)-t)
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg j.le]
      exact (mul_le_mul_of_nonneg_left e j.le).trans_eq (by ring)
    have d := h z (F u) ht.1 m
    have l : expense f z (F u) = u * (⟪f.field.v x,v⟫ + f.rate*residual (r,v)) := by
      unfold expense
      rw [show F u - z = u • (r,v) from add_sub_cancel_left _ _,residual_homogeneous _ j.le]
      change ⟪f.field.v x,x+u • v-x⟫ + _ = _
      rw [add_sub_cancel_left,real_inner_smul_right]
      ring
    rw [l] at d
    simpa only [Pi.add_apply,Function.comp_apply,zero_add,F,zero_smul,add_zero,zero_mul] using d
  simpa only [F,z,zero_smul,add_zero,one_mul] using k

theorem moveFee (h : Compensated f g) {δ : ℝ}
    (hx : 0 ≤ x.1) (hxy : Before x y) (u : δ ≤ 1)
    (p : ℝ × Space) (hp : ‖p‖ ≤ δ) :
    g (x-p) ≤ g (y-p) + (expense f x y + f.field.L * δ * SI.light * (y.1-x.1)) := by
  have a : Before (x-p) (y-p) := by
    simpa only [Before,Prod.fst_sub,Prod.snd_sub,dist_sub_right,sub_sub_sub_cancel_right] using hxy
  have b : -1 ≤ (x-p).1 := by
    have k := (norm_fst_le p).trans hp
    rw [Real.norm_eq_abs] at k
    rw [Prod.fst_sub]
    linarith only [hx,u,k,le_abs_self p.1]
  apply (h _ _ b a).trans
  apply add_le_add le_rfl
  rw [← sub_le_iff_le_add',expense,expense,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,
    Current.work,Current.work,Prod.snd_sub,Prod.snd_sub,sub_sub_sub_cancel_right,← inner_sub_left]
  have l : dist (x.2-p.2) x.2 ≤ δ := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (norm_snd_le p).trans hp
  rw [mul_assoc _ SI.light]
  have j : ‖y.2-x.2‖ ≤ SI.light*(y.1-x.1) := by rw [← dist_eq_norm,dist_comm]; exact hxy
  exact (real_inner_le_norm _ _).trans (mul_le_mul ((f.field.lip _ _).trans
    (mul_le_mul_of_nonneg_left l f.field.pos)) j (norm_nonneg _)
      (mul_nonneg f.field.pos ((norm_nonneg p).trans hp)))

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
