/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapePairing
public import PlasmaLean.Design.CircularMovingGraphLoopPressure

/-! # The differentiated pressure rows in the physical area pairing -/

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

abbrev FieldsAt (K : Set Space) [CompactSpace ↥K] (n : ℕ) (μ : ℝ) :=
  (Pair × ℝ) × loopSpan K n μ → VectorModes

abbrev tr := spectralTrace (s := 18) (by norm_num)

abbrev areaPair (i o : CurvedFace) (l : ℝ) :=
  pairing (r := 18) (by norm_num) i o l

structure Values (i o : CurvedFace) (j : loopSpan K n μ) where
  A : FieldsAt K n μ
  B : FieldsAt K n μ
  C : FieldsAt K n μ
  D : FieldsAt K n μ
  a : ContDiffAt ℝ 1 A (0,j)
  b : ContDiffAt ℝ 1 B (0,j)
  c : ContDiffAt ℝ 1 C (0,j)
  d : ContDiffAt ℝ 1 D (0,j)
  vi : tr.Reference i A B (0,j)
  vo : tr.Reference o C D (0,j)

namespace Values

variable (v : Values i o j)

def pressure (l p q : ℝ) (w : (Pair × ℝ) × loopSpan K n μ) : Pair :=
  (tr.residual (μ*(p-q)/l^2) v.A v.B w,tr.residual (μ*(q-0)/l^2) v.C v.D w)

theorem smooth (l p q : ℝ) : ContDiffAt ℝ 1 (v.pressure l p q) (0,j) :=
  (tr.smooth _ v.a v.b).prodMk (tr.smooth _ v.c v.d)

def motion (x : Pair) (y : ShapeDerivative i o (synthesis 19 x.1) (synthesis 19 x.2)) :=
  tr.PressurePath i v.A v.B (shapePath j x) (synthesis 19 x.1) y.innerSide.Y y.shell.Y ∧
  tr.PressurePath o v.C v.D (shapePath j x) (synthesis 19 x.2) y.shell.Y y.outside.Y

theorem rows (l p q : ℝ) {x : Pair}
    {y : ShapeDerivative i o (synthesis 19 x.1) (synthesis 19 x.2)} (m : v.motion x y) :
    let L := shapePart (v.pressure l p q) j
    synthesis 18 (L x).1 = shapeRow i (synthesis 19 x.1) y.innerSide.Y y.shell.Y ∧
    synthesis 18 (L x).2 = shapeRow o (synthesis 19 x.2) y.shell.Y y.outside.Y := by
  intro L
  constructor
  · funext z
    exact (TraceProduct.direction _ j (v.smooth l p q) x
      ((tr.row z).comp (ContinuousLinearMap.fst ℝ ScalarModes ScalarModes))).unique
        (tr.row_variation i v.A v.B (μ*(p-q)/l^2) m.1 z)
  · funext z
    exact (TraceProduct.direction _ j (v.smooth l p q) x
      ((tr.row z).comp (ContinuousLinearMap.snd ℝ ScalarModes ScalarModes))).unique
        (tr.row_variation o v.C v.D (μ*(q-0)/l^2) m.2 z)

theorem period (pl : 0 < l) (p q : ℝ) {f : Space → ℝ}
    (c : i.ProjectedChange tr v.A v.B (periodPath Pair j)
      (l⁻¹ • (longitudeField + gradient f))) (x : ScalarModes) :
    i.pressureResponse (synthesis 19 x) (longitudeField + gradient f) =
      areaPair i o l (x,0) (periodPart (v.pressure l p q) j 1) := by
  rw [pairing_eq]
  change _ = l * (weightedRow i (synthesis 19 x) (synthesis 18 _) +
    weightedRow o (synthesis 19 0) (synthesis 18 _))
  rw [show synthesis 19 0 = 0 from map_zero (values (s := 19) (by norm_num)),
    show ∀ r, weightedRow o 0 r = 0 from fun _ => by simp [weightedRow],add_zero]
  obtain ⟨Y,dy,eq⟩ := c
  apply i.control_response (synthesis_continuous (by norm_num) _) (synthesis_continuous
    (by norm_num) _) pl
  intro z
  refine (period_row _ j tr i v.A v.B (μ*(p-q)/l^2) (ContinuousLinearMap.fst ℝ ScalarModes ScalarModes)
    (v.smooth l p q) (fun _ => rfl) v.vi (X := 0) (Y := Y) dy.1 dy.2 z).trans ?_
  rw [eq z]

def change (l : ℝ) (w : loopSpan K n μ) (Y : Space → Space) :=
  i.FieldChange tr v.A v.B (incidentPath Pair j w) 0 ∧
  o.FieldChange tr v.C v.D (incidentPath Pair j w) (l⁻¹ • Y)

theorem response (pl : 0 < l) (p q : ℝ) {w : loopSpan K n μ} {Y : Space → Space}
    (c : v.change l w Y) (x : Pair) :
    o.pressureResponse (synthesis 19 x.2) Y =
      areaPair i o l x (incidentPart (v.pressure l p q) j w) := by
  have zero : synthesis 18 (incidentPart (v.pressure l p q) j w).1 = 0 := by
    funext z
    have hz := incident_row _ j tr i v.A v.B (μ*(p-q)/l^2)
      (ContinuousLinearMap.fst ℝ ScalarModes ScalarModes) (v.smooth l p q)
      (fun _ => rfl) v.vi w (X := 0) (Y := 0) c.1.1 c.1.2 z
    exact hz.trans (by simp)
  rw [pairing_eq,zero,show weightedRow i (synthesis 19 x.1) 0 = 0 by simp [weightedRow],zero_add]
  exact o.control_response (synthesis_continuous (by norm_num) _) (synthesis_continuous
    (by norm_num) _) pl Y (incident_row _ j tr o v.C v.D (μ*(q-0)/l^2)
      (ContinuousLinearMap.snd ℝ ScalarModes ScalarModes) (v.smooth l p q)
      (fun _ => rfl) v.vo w (X := 0) (Y := l⁻¹ • Y) c.2.1 c.2.2)

end Values

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
