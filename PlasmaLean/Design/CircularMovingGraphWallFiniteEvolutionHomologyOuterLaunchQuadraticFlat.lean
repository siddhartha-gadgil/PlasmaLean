/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticDemand

/-! # Flat corrections of the plasma launch path -/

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

namespace Quadratic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {g : ℝ → E} {a b c : ℝ} {x y z : E}


theorem Two.smul (p : Two f a b c) (q : Two g x y z) :
    Two (fun t => f t • g t) (a • x) (b • x + a • y)
      (c • x + b • y + (b • y + a • z)) := by
  refine ⟨by rw [p.value,q.value],?_,?_,?_⟩
  · filter_upwards [p.near,q.near] with t i j using i.smul j
  · simpa only [p.value,q.value,add_comm] using! (p.first.smul q.first).deriv
  have h := (p.twice.smul q.first).add (p.first.smul q.twice)
  rw [p.value,q.value,p.slope,q.slope] at h
  apply HasDerivAt.congr_of_eventuallyEq
    (f:=fun t => deriv f t • g t + f t • deriv g t)
  · simpa only [add_comm,add_left_comm,add_assoc] using! h
  filter_upwards [p.near,q.near] with t i j
  simpa only [add_comm] using! (i.hasDerivAt.smul j.hasDerivAt).deriv

theorem Two.flat_left (p : Two f 0 0 0) (q : Two g x y z) :
    Two (fun t => f t • g t) 0 0 0 := by simpa using p.smul q

theorem Two.flat_right (p : Two f a b c) (q : Two g 0 0 0) :
    Two (fun t => f t • g t) 0 0 0 := by simpa using p.smul q

theorem Two.flat_add (p : Two g x y z) {l : ℝ → E} (q : Two l 0 0 0) :
    Two (fun t => g t + l t) x y z := by simpa using p.add q

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
