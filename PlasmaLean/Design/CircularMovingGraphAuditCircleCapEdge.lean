/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleCap

/-! # The equatorial integral of the Gauss primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

namespace Cap
open intervalIntegral

private theorem atan (t : ℝ) : HasDerivAt
    (fun a => arctan (sin a / (2 + cos a))) (p π t) t := by
  have pos : 0 < 2 + cos t := by linarith [neg_one_le_cos t]
  have h := ((hasDerivAt_sin t).div ((hasDerivAt_cos t).const_add 2) pos.ne').arctan
  have rr : denom π t = 5 + 4*cos t := by
    rw [denom,sin_pi,add_zero,← sq,square,factor,cos_pi]
    ring
  convert h using 1
  simp only [p,cos_pi,rr,Pi.div_apply]
  have a : 1 + (sin t / (2 + cos t))^2 = (5 + 4*cos t) / (2 + cos t)^2 := by
    field_simp
    linear_combination sin_sq_add_cos_sq t
  have e : cos t * (2 + cos t) - sin t * -sin t = 1 + 2*cos t := by
    linear_combination sin_sq_add_cos_sq t
  rw [a,e,one_div,inv_div]
  field_simp
  ring

theorem edge : (∫ t in (0:ℝ)..2*π, p π t - p 0 t) = -(2*π) := by
  have h : Continuous (p π) := by
    have he : (fun t => p π t) = fun t => (1+2*cos t)/(5+4*cos t) := by
      ext t
      rw [p,denom,sin_pi,add_zero,← sq,square,factor,cos_pi]
      ring
    rw [show p π = _ from he]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by linarith [neg_one_le_cos t])
  have z : p 0 = fun _ => 1 := by
    ext t
    simp [p,denom,radius,factor]
  rw [z,integral_sub (h.intervalIntegrable _ _) intervalIntegrable_const,
    integral_eq_sub_of_hasDerivAt (fun t _ => atan t) (h.intervalIntegrable _ _),intervalIntegral.integral_const]
  simp

end Cap

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
