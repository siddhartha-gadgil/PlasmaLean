/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeUnits

/-! # Outward heights and the physical pressure residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {l p q : ℝ} {j : loopSpan K n μ}

/-- Both surfaces use inward normal coordinates in the normalized problem.
A unit of physical shell scaling is ℓ times the normalized flow period. -/
def outward (i : CurvedFace) (l : ℝ) (w : (Pair × ℝ) × loopSpan K n μ) :
    (Pair × ℝ) × loopSpan K n μ :=
  ((-w.1.1,(l*flowPeriod i)*w.1.2),w.2)

@[simp] theorem outward_base (i : CurvedFace) (l : ℝ) (j : loopSpan K n μ) :
    outward i l (0,j) = (0,j) := by simp [outward]

theorem outward_shell (i : CurvedFace) (pl : 0 < l) (pf : 0 < flowPeriod i)
    (B : Pair → VectorModes) (w : (Pair × ℝ) × loopSpan K n μ) :
    shellControl (l⁻¹ * (flowPeriod i)⁻¹) B (outward i l w) =
      (1 + w.1.2) • B (-w.1.1) := by
  have h : (l*flowPeriod i)*w.1.2*(l⁻¹ * (flowPeriod i)⁻¹) = w.1.2 := by field_simp
  simp [shellControl,outward,h]

def coordinates (i : CurvedFace) (l : ℝ) :
    (Pair × ℝ) × loopSpan K n μ →L[ℝ] (Pair × ℝ) × loopSpan K n μ where
  toFun := outward i l
  map_add' := by intros; simp [outward,mul_add,add_comm]
  map_smul' := by intros; simp [outward,mul_left_comm]
  cont := by unfold outward; fun_prop

namespace Values

variable (v : Values i o j)

def physical (l p q : ℝ) (w : (Pair × ℝ) × loopSpan K n μ) : Pair :=
  (-(l^2/μ)) • v.pressure l p q (outward i l w)

theorem physical_row (hp : 0 < μ) (pl : 0 < l) (p q : ℝ)
    (a b : FieldsAt K n μ) (w : (Pair × ℝ) × loopSpan K n μ) (z : Plane) :
    synthesis 18 ((-(l^2/μ)) • tr.residual (μ*(p-q)/l^2) a b w) z =
      p-q + (‖l • tr.field z (a w)‖^2 - ‖l • tr.field z (b w)‖^2)/(2*μ) := by
  change tr.row z _ = _
  rw [map_smul,tr.eval_residual,smul_eq_mul,norm_smul,norm_smul,Real.norm_of_nonneg pl.le]
  field_simp
  ring

theorem physical_eq (hp : 0 < μ) (pl : 0 < l) (p q : ℝ)
    (w : (Pair × ℝ) × loopSpan K n μ) (z : Plane) :
    let y := outward i l w
    synthesis 18 (v.physical l p q w).1 z =
      p-q + (‖l • tr.field z (v.A y)‖^2 - ‖l • tr.field z (v.B y)‖^2)/(2*μ) ∧
    synthesis 18 (v.physical l p q w).2 z =
      q + (‖l • tr.field z (v.C y)‖^2 - ‖l • tr.field z (v.D y)‖^2)/(2*μ) := by
  intro y
  exact ⟨physical_row hp pl p q v.A v.B y z,
    (physical_row hp pl q 0 v.C v.D y z).trans (by rw [sub_zero])⟩

end Values

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
