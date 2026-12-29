/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleCap

/-! # Differentiating the primitive including the equator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

namespace Cap

theorem first {θ : ℝ} (h : θ ∈ Icc 0 π) (t : ℝ) :
    HasDerivAt (fun a => p a t) (dp θ t) θ := by
  have nn : 1 + 2 * factor θ t ≠ 0 := by
    have h0 := factor_nonneg θ t
    positivity
  have d := (((((hasDerivAt_cos θ).const_sub 1).mul_const (1+cos t)).const_mul 2).const_add 1).sqrt nn
  have dr : HasDerivAt (fun a => radius a t) (sin θ*(1+cos t)/radius θ t) θ := by
    convert! d using 1
    unfold radius factor
    ring
  have dg : HasDerivAt (fun a => denom a t)
      ((2*radius θ t + sin θ)*sin θ*(1+cos t)/radius θ t + radius θ t*cos θ) θ := by
    convert! dr.mul (dr.add (hasDerivAt_sin θ)) using 1
    simp only [Pi.add_apply]
    ring
  have dn := (((hasDerivAt_cos θ).const_sub 1).mul_const (cos t)).const_add 1
  convert! dn.div dg (clear h t).ne' using 1
  simp only [neg_neg,dp]

theorem second {θ : ℝ} (h : θ ∈ Icc 0 π) (t : ℝ) :
    HasDerivAt (q θ) (dq θ t) t := by
  have nn : 1 + 2 * factor θ t ≠ 0 := by
    have h0 := factor_nonneg θ t
    positivity
  have d := (((((hasDerivAt_cos t).const_add 1).const_mul (1-cos θ)).const_mul 2).const_add 1).sqrt nn
  have dr : HasDerivAt (radius θ) (-(1-cos θ)*sin t/radius θ t) t := by
    convert! d using 1
    unfold radius factor
    ring
  have dg : HasDerivAt (denom θ)
      (-(2*radius θ t + sin θ)*(1-cos θ)*sin t/radius θ t) t := by
    convert! dr.mul (dr.add_const (sin θ)) using 1
    ring
  have dn := (hasDerivAt_sin t).const_mul (-sin θ)
  exact dn.div dg (clear h t).ne'

theorem continuousAt_dp {θ : ℝ} (h : θ ∈ Icc 0 π) (t : ℝ) :
    ContinuousAt (Function.uncurry dp) (θ,t) := by
  have cr : Continuous (Function.uncurry radius) := by
    unfold Function.uncurry radius factor
    fun_prop
  have cd : Continuous (Function.uncurry denom) := by
    unfold Function.uncurry denom radius factor
    fun_prop
  have cr' : ContinuousAt (fun p : ℝ × ℝ => radius p.1 p.2) (θ,t) := cr.continuousAt
  have cd' : ContinuousAt (fun p : ℝ × ℝ => denom p.1 p.2) (θ,t) := cd.continuousAt
  unfold Function.uncurry dp
  fun_prop (disch := first | exact (positive θ t).ne' | exact pow_ne_zero _ (clear h t).ne')

end Cap

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
