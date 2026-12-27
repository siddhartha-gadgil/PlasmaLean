/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceSquare

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Spatial

abbrev Base := Space × ℝ
abbrev Grad := Space →L[ℝ] ℝ

structure Partials (φ a : Base → ℝ) (b : Base → Grad) : Prop where
  deriv : ∀ y s, HasDerivAt (fun t => φ (y,t)) (a (y,s)) s ∧
      HasFDerivAt (fun w => φ (w,s)) (b (y,s)) y
  time : Continuous a
  space : Continuous b

variable {φ a : Base → ℝ} {b : Base → Grad}

open ContinuousLinearMap

theorem Partials.joint (r : Partials φ a b) (x : Base) :
    HasFDerivAt φ ((b x).comp (fst ℝ Space ℝ) + a x • snd ℝ Space ℝ) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε pe
  have p := half_pos pe
  have g := (r.deriv x.1 x.2).2
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at g
  obtain ⟨δ,pd,d⟩ := Metric.continuousAt_iff.mp (r.time.continuousAt (x:=x)) (ε/2) p
  have e : Tendsto (Prod.fst : Base → Space) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [e.eventually (g p),Metric.ball_mem_nhds (0:Base) pd] with h hg hh
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hh
  have f (t : ℝ) (ht : t ∈ ball x.2 δ) : ‖a (x.1+h.1,t)-a x‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (d (by rw [Prod.dist_eq,max_lt_iff]; simpa only [dist_eq_norm,add_sub_cancel_left]
      using And.intro hh.1 (show ‖t-x.2‖ < δ from by rwa [← dist_eq_norm]))).le
  have l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (((r.deriv (x.1+h.1) t).1.sub ((hasDerivAt_id' t).const_mul (a x)))).hasDerivWithinAt)
    (by simpa only [mul_one] using f) (convex_ball x.2 δ) (mem_ball_self pd)
    (show x.2+h.2 ∈ ball x.2 δ by rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; exact hh.2)
  rw [add_sub_cancel_left] at l
  have m := (norm_add_le _ _).trans (add_le_add hg l)
  simp only [Pi.sub_apply] at m
  simp only [add_apply,comp_apply,smul_apply,smul_eq_mul]
  refine le_trans (le_of_eq ?_) (m.trans ?_)
  · congr 1
    change φ (x.1+h.1,x.2+h.2) - φ x - (b x h.1+a x*h.2) = _
    simp only [Prod.mk.eta]
    ring
  exact (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le h) p.le)
    (mul_le_mul_of_nonneg_left (norm_snd_le h) p.le)).trans_eq (by ring)

theorem Partials.smooth (r : Partials φ a b) : ContDiff ℝ 1 φ := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (r.joint x).differentiableAt,?_⟩
  rw [show fderiv ℝ φ = _ from funext fun x => (r.joint x).fderiv]
  exact (r.space.clm_comp continuous_const).add (r.time.smul continuous_const)

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
