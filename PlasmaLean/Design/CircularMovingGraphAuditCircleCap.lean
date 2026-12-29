/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleSpan

/-! # The hemispherical primitive of the circular Gauss kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

namespace Cap

def radius (θ t : ℝ) := √(1 + 2 * factor θ t)

def denom (θ t : ℝ) := radius θ t * (radius θ t + sin θ)

theorem positive (θ t : ℝ) : 0 < radius θ t := by
  have h := factor_nonneg θ t
  unfold radius
  positivity

theorem square (θ t : ℝ) : radius θ t ^ 2 = 1 + 2 * factor θ t := by
  have h := factor_nonneg θ t
  exact Real.sq_sqrt (by positivity)

theorem clear {θ : ℝ} (h : θ ∈ Icc 0 π) (t : ℝ) : 0 < denom θ t :=
  mul_pos (positive _ _) (add_pos_of_pos_of_nonneg (positive _ _) (sin_nonneg_of_mem_Icc h))

/-- The two components of the primitive on the upper hemisphere. -/
def p (θ t : ℝ) := (1 + (1-cos θ)*cos t) / denom θ t
def q (θ t : ℝ) := (-sin θ*sin t) / denom θ t

def dp (θ t : ℝ) :=
  (sin θ*cos t*denom θ t - (1+(1-cos θ)*cos t)*
   ((2*radius θ t + sin θ)*sin θ*(1+cos t)/radius θ t + radius θ t*cos θ)) /
     denom θ t ^ 2

def dq (θ t : ℝ) :=
  (-sin θ*cos t*denom θ t - (-sin θ*sin t)*
   (-(2*radius θ t + sin θ)*(1-cos θ)*sin t/radius θ t)) / denom θ t ^ 2

private theorem algebra (R s a b w : ℝ) (rp : 0 < R) (sg : 0 ≤ s)
    (rr : R ^ 2 = 1 + 2 * ((1-a)*(1+b))) (sq : s ^ 2 + a ^ 2 = 1)
    (ws : w ^ 2 + b ^ 2 = 1) :
    (s*b*(R*(R+s)) - (1+(1-a)*b)*((2*R+s)*s*(1+b)/R+R*a))/(R*(R+s))^2 -
    (-s*b*(R*(R+s)) - (-s*w)*(-(2*R+s)*(1-a)*w/R))/(R*(R+s))^2 =
    (R ^ 3)⁻¹ * ((1-a)*(1+b)-1) := by
  let C := (1-a)*(1+b)-1
  let A := 1+(1-a)*b
  have h : b*R^2 - (A*(1+b) - (1-a)*w^2) = C := by
    dsimp [C,A]
    linear_combination b * rr + (1-a) * ws
  have h' : b*s^2 - A*a = C := by
    dsimp [C,A]
    linear_combination b * sq
  have rs : 0 < R + s := by positivity
  field_simp
  dsimp [A,C] at h h'
  linear_combination (2*R+s)*s*h + R^2*h'

theorem identity {θ : ℝ} (h : θ ∈ Icc 0 π) (t : ℝ) :
    dp θ t - dq θ t = kernel θ t :=
  algebra (radius θ t) (sin θ) (cos θ) (cos t) (sin t) (positive _ _)
    (sin_nonneg_of_mem_Icc h) (square _ _) (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq _)

end Cap

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
