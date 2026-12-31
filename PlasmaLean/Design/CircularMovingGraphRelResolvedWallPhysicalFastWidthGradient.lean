/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthEndpoint

/-! # A fixed lower bound on the gradient inside the warm half-layer -/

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

/-- Before the first time a smooth fraction drops to one half it must
decrease at an average slope of at least 1/(4r) somewhere along a chord. -/
theorem warm_slope {f : ℝ → ℝ} (p : 0 < r) (h : Differentiable ℝ f)
    (a : f (-r) = 1) (b : f r = 0) :
    ∃ t ∈ Icc (-r) r, 1/2 < f t ∧ 1/4 ≤ r * |deriv f t| := by
  have j := neg_lt_self p
  have c := (isCompact_Icc (a:=-r) (b:=r)).inter_right (isClosed_le h.continuous
    (continuous_const (y:=(1/2:ℝ))))
  obtain ⟨s,⟨v,w⟩,before⟩ := c.exists_isLeast
    ⟨r,right_mem_Icc.mpr j.le,show f r ≤ 1/2 by rw [b]; norm_num⟩
  change f s ≤ 1/2 at w
  have d : -r < s := v.1.lt_of_ne (fun e => by rw [← e,a] at w; norm_num at w)
  obtain ⟨t,ht,k⟩ := exists_deriv_eq_slope f d h.continuous.continuousOn h.differentiableOn
  have i : t ∈ Icc (-r) r := ⟨ht.1.le,ht.2.le.trans v.2⟩
  refine ⟨t,i,lt_of_not_ge (fun v => ht.2.not_ge (before ⟨i,v⟩)),?_⟩
  rw [a] at k
  have q := (eq_div_iff (sub_pos.mpr d).ne').mp k
  have m : s - -r ≤ 2*r := by linarith only [v.2]
  linarith only [w, q,mul_le_mul_of_nonneg_right (neg_le_abs (deriv f t)) (sub_pos.mpr d).le,
    mul_le_mul_of_nonneg_right m (abs_nonneg (deriv f t))]

open InnerProductSpace

/-- At some point in the radius-r ball the scale is exactly one.
Its gradient is large even if the smoothing function is flat at both edges. -/
theorem warm_gradient {O : Set Space} (h : Rolling O R) {p : Space} (hp : p ∈ frontier O)
    (a : 0 < r) (s : r ≤ R) :
    ∃ x ∈ closedBall p r, 1/2 < fraction r O x ∧
      1/4 ≤ r * ‖gradient (fraction r O) x‖ := by
  obtain ⟨n,k,i,e⟩ := h.normal p hp
  let X (t : ℝ) := p + t • n
  have d (t) : HasDerivAt X n t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const n).const_add p
  have q := (smooth_fraction h.bounded a).differentiable (by simp)
  have df (t : ℝ) : HasDerivAt (fraction r O ∘ X)
      (fderiv ℝ (fraction r O) (X t) n) t :=
    (q _).hasFDerivAt.comp_hasDerivAt t (d t)
  have f : (fraction r O ∘ X) (-r) = 1 := by
    apply fraction_inside a
    intro z m
    apply i
    have j : dist (X (-r)) (p - R • n) = R-r := by
      rw [dist_eq_norm,show X (-r) - (p - R • n) = (R-r) • n by unfold X; module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr s),k,mul_one]
    apply (dist_triangle z (X (-r)) (p - R • n)).trans_lt
    linarith only [mem_ball.mp m,j]
  obtain ⟨t,l,b,y⟩ := warm_slope a (fun u => (df u).differentiableAt)
    f (Onset.Sensor.zero_ray h k e a s)
  refine ⟨X t,?_,b,y.trans (mul_le_mul_of_nonneg_left ?_ a.le)⟩
  · rw [mem_closedBall,dist_eq_norm,show X t - p = t • n by simp [X],
      norm_smul,Real.norm_eq_abs,k,mul_one]
    exact abs_le.mpr l
  rw [(df t).deriv,← inner_gradient_left]
  simpa only [k,mul_one] using abs_real_inner_le_norm (gradient (fraction r O) (X t)) n

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
