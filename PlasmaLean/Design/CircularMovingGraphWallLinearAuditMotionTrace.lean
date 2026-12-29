/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMotionSmooth

/-! # Divergence and the rank-one differentiation formula -/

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

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric

def trace : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := divOp
      map_add' := by intro X Y; simp [divOp,Finset.sum_add_distrib]
      map_smul' := by intro a X; simp [divOp,Finset.mul_sum] }

theorem trace_right (L : Space →L[ℝ] ℝ) (x : Space) :
    trace (L.smulRight x) = L x := by
  have r : ∑ i, x i • coordVec i = x := by
    ext i
    fin_cases i <;> simp [coordVec,Fin.sum_univ_three]
  change divOp _ = _
  conv_rhs => rw [← r,map_sum]
  simp [divOp,mul_comm]

theorem integral_trace (cp : IsCompact (closure D)) (r : ContDiff ℝ 1 V)
    (p : 0 < t) (X : ShellL2 D) (x : Space) :
    fieldDiv (motion V t X) x = ∫ y in D, trace (derivand V t X x y) := by
  rw [fieldDiv,(derivative cp r p X x).fderiv,trace.integral_comp_comm
    (derivand_int cp r p X x)]
  rfl

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
