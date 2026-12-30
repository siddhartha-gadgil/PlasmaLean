/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPeriodAlign

/-! # The angular differential about the reference circle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
open Contract

namespace Polar

def radial (x : Space) : ℝ := √(x 0 ^ 2 + x 1 ^ 2) - 1
def height (x : Space) : ℝ := x 2

def den (θ : ℝ) (x : Space) : ℝ := radial x * cos θ + height x * sin θ
def num (θ : ℝ) (x : Space) : ℝ := height x * cos θ - radial x * sin θ

def chart (θ : ℝ) (x : Space) : ℝ := θ + arctan (num θ x / den θ x)

def angleForm (x : Space) : Space →L[ℝ] ℝ :=
  (radial x ^ 2 + height x ^ 2)⁻¹ •
    (radial x • fderiv ℝ height x - height x • fderiv ℝ radial x)

def field (x : Space) : Space := (toDual ℝ Space).symm (angleForm x)

variable {x : Space} {θ : ℝ}

theorem regular (h : x ∈ domain) :
    ContDiffAt ℝ 2 radial x ∧ ContDiffAt ℝ 2 height x := by
  have n : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := ne_of_gt h
  unfold radial height
  constructor
  · exact (ContDiffAt.sqrt (f := fun y : Space => y 0^2 + y 1^2) (n := 2) (by fun_prop) n).sub contDiffAt_const
  · fun_prop

theorem local_chart (h : x ∈ domain) (d : den θ x ≠ 0) :
    ContDiffAt ℝ 2 (chart θ) x ∧ HasFDerivAt (chart θ) (angleForm x) x := by
  obtain ⟨r,z⟩ := regular h
  have c : ContDiffAt ℝ 2 (den θ) x := (r.mul contDiffAt_const).add (z.mul contDiffAt_const)
  have s : ContDiffAt ℝ 2 (num θ) x := (z.mul contDiffAt_const).sub (r.mul contDiffAt_const)
  refine ⟨contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp x (s.div c d)),?_⟩
  have p := (r.differentiableAt (by norm_num)).hasFDerivAt
  have q := (z.differentiableAt (by norm_num)).hasFDerivAt
  have u := (q.mul_const (cos θ)).sub (p.mul_const (sin θ))
  have v := (p.mul_const (cos θ)).add (q.mul_const (sin θ))
  have w := u.mul ((hasDerivAt_inv d).comp_hasFDerivAt x v)
  have a := ((Real.hasDerivAt_arctan _).comp_hasFDerivAt x w).const_add θ
  change HasFDerivAt (fun y => θ + arctan (num θ y / den θ y)) _ _
  simp only [div_eq_mul_inv]
  convert a using 1
  · rfl
  ext t
  simp [angleForm]
  have sum : num θ x ^ 2 + den θ x ^ 2 = radial x ^ 2 + height x ^ 2 := by
    unfold den num
    linear_combination (radial x ^ 2 + height x ^ 2) * Real.sin_sq_add_cos_sq θ
  have a0 : radial x ^ 2 + height x ^ 2 ≠ 0 := sum ▸ (by positivity : num θ x ^ 2 + den θ x ^ 2 ≠ 0)
  field_simp
  unfold den
  ring

end Polar

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
