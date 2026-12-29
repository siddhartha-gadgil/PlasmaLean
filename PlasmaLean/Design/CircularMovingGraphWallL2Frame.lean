/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Square

/-! # Reference flux densities and the two half-order costs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

/-- The densities include the change of area. Their interpretation as
pullbacks of physical fields is separate from the estimate. -/
structure Frame (i : CurvedFace) (X Y : Map3) : Prop where
  cx : ContDiff ℝ 1 X
  cy : ContDiff ℝ 1 Y
  tx : ∀ q, ∃ u, fderiv ℝ i.toTestFace.map q u = X q
  ty : ∀ q, ∃ u, fderiv ℝ i.toTestFace.map q u = Y q
  per : ∀ t : Plane, t = (2*π,0) ∨ t = (0,2*π) →
    ∀ q, X (q+t) = X q ∧ Y (q+t) = Y q
  ind : ∀ q (a : Plane), a.1 • X q + a.2 • Y q = 0 → a = 0

def weight (i : CurvedFace) (q : Plane) := i.area q * i.speed q

def weighted (i : CurvedFace) (f : Label) : Label := fun q => f q * weight i q

/-- Explicit summability, so a divergent series cannot be interpreted as
a zero value of the total Fourier cost. -/
def Half (i : CurvedFace) (f : Label) : Prop :=
  Summable fun k => halfWeight k * ‖loadCoeff (weighted i f) k‖^2

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
