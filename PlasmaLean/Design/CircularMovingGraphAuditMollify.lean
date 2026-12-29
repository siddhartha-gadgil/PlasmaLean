/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierMollify

/-! # Smooth angular multipliers at C¹ regularity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallL2

open scoped Classical

open WallPath.Nonlinear.Evolution.Homology.Outer.LaunchTest.FourierTest

local instance : (volume : Measure Plane).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

private def square := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)

private theorem reduce {E : Type*} {f : Plane → E}
    (px : ∀ x t, f (x+2*π,t) = f (x,t)) (pt : ∀ x t, f (x,t+2*π) = f (x,t))
    (q : Plane) : ∃ y ∈ square, f y = f q := by
  obtain ⟨x,t⟩ := q
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun x => f (x,t-k • (2*π))) (2*π) := fun _ => px _ _
  have et : Function.Periodic (fun t => f (x,t)) (2*π) := pt x
  exact ⟨(x-n • (2*π),t-k • (2*π)),⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩,
    (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)⟩

theorem periodic_uniform {E : Type*} [MetricSpace E] {f : Plane → E} (c : Continuous f)
    (px : ∀ x t, f (x+2*π,t) = f (x,t)) (pt : ∀ x t, f (x,t+2*π) = f (x,t)) :
    UniformContinuous f := by
  have cp : IsCompact square := isCompact_Icc.prod isCompact_Icc
  apply Metric.uniformContinuous_iff.mpr
  intro ε pe
  obtain ⟨d,pd,small⟩ := Metric.uniformContinuousOn_iff.mp
    ((cp.cthickening (r := 1)).uniformContinuousOn_of_continuous c.continuousOn) ε pe
  refine ⟨min d 1,lt_min pd one_pos,?_⟩
  intro x y h
  let F := fun w => dist (f (w+(x-y))) (f w)
  obtain ⟨z,hz,e⟩ := reduce (f := F)
    (fun a b => by unfold F;rw [show x-y = ((x-y).1,(x-y).2) from rfl]; simp only [Prod.mk_add_mk,add_right_comm a (2*π),px])
    (fun a b => by unfold F;rw [show x-y = ((x-y).1,(x-y).2) from rfl]; simp only [Prod.mk_add_mk,add_right_comm b (2*π),pt]) y
  have hd : dist (z+(x-y)) z = dist x y := by rw [dist_eq_norm,add_sub_cancel_left,dist_eq_norm]
  unfold F at e
  rw [show y+(x-y)=x by abel] at e
  rw [← e]
  exact small _ (mem_cthickening_of_dist_le _ _ _ _ hz (hd.le.trans (lt_min_iff.mp h).2.le))
    _ (self_subset_cthickening _ hz) (hd.le.trans_lt (lt_min_iff.mp h).1)

theorem mollify_deriv_one (b : ContDiffBump (0 : Plane)) {h : Plane → ℝ}
    (c : ContDiff ℝ 1 h) {C : ℝ} (d : ∀ z, ‖fderiv ℝ h z‖ ≤ C) (z : Plane) :
    fderiv ℝ (mollify b h) z = mollify b (fderiv ℝ h) z := by
  let F := fun x y : Plane => b.normed volume y • h (x-y)
  let D := fun x y : Plane => b.normed volume y • fderiv ℝ h (x-y)
  have t (x : Plane) : Continuous (F x) :=
    b.continuous_normed.smul (c.continuous.comp (continuous_const.sub continuous_id))
  have k : HasCompactSupport (F z) :=
    b.hasCompactSupport_normed.smul_right (f':=fun y => h (z-y))
  have u : Continuous (D z) :=
    b.continuous_normed.smul ((c.continuous_fderiv (by norm_num)).comp
      (continuous_const.sub continuous_id))
  have q : HasFDerivAt (fun x => ∫ y, F x y) (∫ y, D z y) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=F) (F':=D)
      (s:=univ) univ_mem (Eventually.of_forall fun x => (t x).aestronglyMeasurable)
      ((t z).integrable_of_hasCompactSupport k) u.aestronglyMeasurable ?_
      ((b.integrable_normed (μ:=volume)).norm.mul_const C) ?_
    · filter_upwards with y
      intro x _
      unfold D
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (d _) (norm_nonneg _)
    filter_upwards with y
    intro x _
    have h' : HasFDerivAt (fun w => h (w-y)) (fderiv ℝ h (x-y)) x :=
      ((c.differentiable (by norm_num) (x-y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y))
    exact h'.const_smul (b.normed volume y)
  exact q.fderiv

/-- Periodic C¹ labels can be smoothed in the uniform C¹ norm. -/
theorem approximate {h : Plane → ℝ} (c : ContDiff ℝ 1 h) (p : Periodic h)
    (ε : ℝ) (pe : 0 < ε) :
    ∃ g, ContDiff ℝ ∞ g ∧ Periodic g ∧
      ∀ z, ‖h z - g z‖ ≤ ε ∧ ‖fderiv ℝ h z - fderiv ℝ g z‖ ≤ ε := by
  have ch := c.continuous
  have cd := c.continuous_fderiv one_ne_zero
  obtain ⟨dx,dy⟩ := deriv_period p
  obtain ⟨a,ha,u⟩ := Metric.uniformContinuous_iff.mp (periodic_uniform ch p.first p.second) ε pe
  obtain ⟨d,hd,v⟩ := Metric.uniformContinuous_iff.mp (periodic_uniform cd dx dy) ε pe
  have cp : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,r⟩ := cp.exists_bound_of_continuousOn cd.continuousOn
  have bound (z) : ‖fderiv ℝ h z‖ ≤ K := by
    obtain ⟨y,m,e⟩ := reduce dx dy z
    rw [← e]
    exact r y m
  have pd := lt_min ha hd
  let b : ContDiffBump (0:Plane) := ⟨min a d/2,min a d,half_pos pd,half_lt_self pd⟩
  refine ⟨mollify b h,mollify_smooth _ ch,mollify_period _ p,fun z => ?_⟩
  rw [mollify_deriv_one b c bound]
  constructor
  · rw [← dist_eq_norm,dist_comm]
    apply ContDiffBump.dist_normed_convolution_le ch.aestronglyMeasurable
    exact fun _ hx => (u (lt_min_iff.mp (mem_ball.mp hx)).1).le
  · rw [← dist_eq_norm,dist_comm]
    apply ContDiffBump.dist_normed_convolution_le cd.aestronglyMeasurable
    exact fun _ hx => (v (lt_min_iff.mp (mem_ball.mp hx)).2).le

end WallL2

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
