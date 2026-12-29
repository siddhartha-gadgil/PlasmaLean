/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchForced

/-! # Angular regularity of a pressure functional -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip



/-- A functional of angular labels whose translates act smoothly on a
fixed auxiliary normed space. Only the action on periodic C² labels is
relevant. -/
structure SmoothOrbit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : (Plane → ℝ) → E) (L : (Plane → ℝ) → ℝ) : Prop where
  add : ∀ f g : Plane → ℝ, ContDiff ℝ 2 f → Periodic f →
    ContDiff ℝ 2 g → Periodic g → L (f+g) = L f + L g
  smul : ∀ (r : ℝ) (f : Plane → ℝ), ContDiff ℝ 2 f → Periodic f → L (r • f) = r * L f
  bound : ∃ C > (0:ℝ), ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
    ∀ R : ℝ, 0 ≤ R → (∀ z, ‖h z‖ ≤ R ∧ ‖fderiv ℝ h z‖ ≤ R) → ‖M h‖ ≤ C * R
  orbit : ∀ e : Plane, ∃ A : ℝ → E →L[ℝ] ℝ, ContDiffAt ℝ 12 A 0 ∧
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
      L (fun z => h (z + a • e)) = A a (M h)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
