/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeWave

/-! # Kirchhoff wave costs with a prescribed coefficient -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry


/-- The coefficient is prescribed before fixing the embedded sheet.
The required scale may depend on its geometry and the time horizon. -/
def UniformM7 (F : Plane → Space) (S C : ℝ) :=
  ∀ᶠ L : ℝ in atTop, ∀ (X : Space) (φ : ℝ → ENNReal),
    wave (L • F) S X φ ≤ ENNReal.ofReal C * ∫⁻ t in Ioc 0 S, φ t

theorem UniformM7.m7 {F : Plane → Space} {S C : ℝ} (h : UniformM7 F S C)
    (p : 0 ≤ C) : M7 F S :=
  ⟨C,p,h⟩

end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
