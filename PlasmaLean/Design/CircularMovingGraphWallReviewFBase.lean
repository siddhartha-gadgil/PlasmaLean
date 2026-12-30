/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.Calculus.Rademacher
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMotionTrace

/-! # Distributional vector equations and smoothing -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution with a scalar test kernel, acting componentwise. -/
def smooth (K : Space → ℝ) (u : Space → E) (x : Space) :=
  ∫ y, K (x-y) • u y

/-- Weak divergence. On a half-space this includes vanishing normal trace,
since the test need not vanish at the plane. -/
def Div (D : Set Space) (u : Space → Space) (d : Space → ℝ) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x in D, fderiv ℝ φ x (u x) + φ x * d x) = 0

/-- Weak advection, tested in the open domain. -/
def Along (D : Set Space) (b u q : Space → Space) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∫ x in D, (fderiv ℝ φ x (b x) + φ x * fieldDiv b x) • u x + φ x • q x) = 0

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
