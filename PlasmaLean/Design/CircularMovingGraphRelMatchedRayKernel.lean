/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedStress

/-! # The local symmetric divergence kernel in three dimensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


/-- The derivative of the probability bump is taken at the initial
point b. The terminal point y carries the body force F. -/
def weight (ψ : Space → ℝ) (y b : Space) :=
  3 * ψ b - fderiv ℝ ψ b (y - b)

def scalar (ψ : Space → ℝ) (y b : Space) :=
  fderiv ℝ ψ b (y - b) - 4 * ψ b

def pair (ψ : Space → ℝ) (F y b v : Space) :=
  weight ψ y b * ⟪F,v⟫ + fderiv ℝ ψ b F * ⟪y-b,v⟫

/-- A contracted symmetric tensor. This is the part of the correction
integrated on segments joining b to y. -/
def row (ψ : Space → ℝ) (F y b v : Space) : Space :=
  (weight ψ y b * ⟪y-b,v⟫) • F + pair ψ F y b v • (y-b)

theorem row_symmetric (ψ : Space → ℝ) (F y b v w : Space) :
    ⟪row ψ F y b v,w⟫ = ⟪v,row ψ F y b w⟫ := by
  simp only [row,pair,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm v F,real_inner_comm v (y-b)]
  ring

variable {ψ : Space → ℝ}

theorem smooth_weight (d : ContDiff ℝ ∞ ψ) (y : Space) :
    ContDiff ℝ ∞ (weight ψ y) :=
  (contDiff_const.mul d).sub ((d.fderiv_right (by simp)).clm_apply (contDiff_const.sub contDiff_id))

theorem smooth_scalar (d : ContDiff ℝ ∞ ψ) (y : Space) :
    ContDiff ℝ ∞ (scalar ψ y) :=
  ((d.fderiv_right (by simp)).clm_apply (contDiff_const.sub contDiff_id)).sub (contDiff_const.mul d)

theorem smooth_pair (d : ContDiff ℝ ∞ ψ) (F y v : Space) :
    ContDiff ℝ ∞ (fun b => pair ψ F y b v) :=
  ((smooth_weight d y).mul contDiff_const).add
    (((d.fderiv_right (by simp)).clm_apply contDiff_const).mul
      ((contDiff_const.sub contDiff_id).inner ℝ contDiff_const))

theorem smooth_row (d : ContDiff ℝ ∞ ψ) (F y v : Space) :
    ContDiff ℝ ∞ (fun b => row ψ F y b v) :=
  (((smooth_weight d y).mul ((contDiff_const.sub contDiff_id).inner ℝ contDiff_const)).smul
    contDiff_const).add ((smooth_pair d F y v).smul (contDiff_const.sub contDiff_id))

theorem derivative_weight (d : ContDiff ℝ ∞ ψ) (y b h : Space) :
    fderiv ℝ (weight ψ y) b h =
      4 * fderiv ℝ ψ b h - fderiv ℝ (fderiv ℝ ψ) b h (y-b) := by
  have a := (d.differentiable (by simp) b).hasFDerivAt
  have dd : ContDiff ℝ ∞ (fderiv ℝ ψ) := d.fderiv_right (by simp)
  have c := (dd.differentiable (by simp) b).hasFDerivAt
  have r := ((hasFDerivAt_const (𝕜 := ℝ) (3:ℝ) b).mul a).sub
    (c.clm_apply ((hasFDerivAt_const (𝕜 := ℝ) y b).sub (hasFDerivAt_id (𝕜 := ℝ) b)))
  have rd : HasFDerivAt (weight ψ y) _ b := r
  rw [rd.fderiv]
  simp
  ring

theorem derivative_scalar (d : ContDiff ℝ ∞ ψ) (y b h : Space) :
    fderiv ℝ (scalar ψ y) b h =
      fderiv ℝ (fderiv ℝ ψ) b h (y-b) - 5 * fderiv ℝ ψ b h := by
  have a := (d.differentiable (by simp) b).hasFDerivAt
  have dd : ContDiff ℝ ∞ (fderiv ℝ ψ) := d.fderiv_right (by simp)
  have c := (dd.differentiable (by simp) b).hasFDerivAt
  have r := (c.clm_apply ((hasFDerivAt_const (𝕜 := ℝ) y b).sub (hasFDerivAt_id (𝕜 := ℝ) b))).sub
    ((hasFDerivAt_const (𝕜 := ℝ) (4:ℝ) b).mul a)
  have rd : HasFDerivAt (scalar ψ y) _ b := r
  rw [rd.fderiv]
  simp
  ring

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
