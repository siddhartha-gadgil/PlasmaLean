/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFReflectDiv

/-! # Pointwise divergence of the reflected advecting velocity -/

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
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {x : Space}

theorem inner_derivative (b : Space → Space) (p : x ∈ H) :
    fderiv ℝ (flip b) x = fderiv ℝ b x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [open_H.mem_nhds p] with y hy
  exact flip_in hy b

theorem outer_derivative (b : Space → Space) (p : x ∈ H) (v : Space) :
    fderiv ℝ (flip b) (mirror x) v = mirror (fderiv ℝ b x (mirror v)) := by
  have a : flip b ∘ mirror =ᶠ[𝓝 x] mirror ∘ b := by
    filter_upwards [open_H.mem_nhds p] with y hy
    exact flip_out hy b
  have e := mirror_chain (flip b) x (mirror v)
  rw [mirror_mirror,a.fderiv_eq,mirror.comp_fderiv] at e
  exact e.symm

theorem inner_div (b : Space → Space) (p : x ∈ H) :
    fieldDiv (flip b) x = fieldDiv b x := by
  simp only [fieldDiv,inner_derivative b p]

theorem outer_div (b : Space → Space) (p : x ∈ H) :
    fieldDiv (flip b) (mirror x) = fieldDiv b x := by
  have e : mirror (coordVec 2) = -coordVec 2 := by
    simp [mirror_formula,coordVec,two_smul]
  have a : mirror (coordVec 0) = coordVec 0 := mirror_fixed (by simp [coordVec])
  have c : mirror (coordVec 1) = coordVec 1 := mirror_fixed (by simp [coordVec])
  simp only [fieldDiv,divOp,Fin.sum_univ_three,outer_derivative b p,e,a,c,mirror_axis,
    map_neg,PiLp.neg_apply,neg_neg]
  simp [mirror_formula,coordVec]

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
