/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticStraight

/-! # Inverting the two pressure equations without losing an order in time -/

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

variable {x y z u v w r s β γ : ℝ} {f g L : ℝ → ℝ}


theorem Two.congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b c : E} (h : Two f a b c) (j : g =ᶠ[𝓝 (0:ℝ)] f) :
    Two g a b c := by
  refine ⟨j.self_of_nhds.trans h.value,?_,j.deriv_eq.trans h.slope,?_⟩
  · filter_upwards [h.near,j.eventuallyEq_nhds] with t e y using e.congr_of_eventuallyEq y
  exact h.twice.congr_of_eventuallyEq (j.eventuallyEq_nhds.mono fun _ e => e.deriv_eq)

theorem ratio (a : Two f 1 u v) (b : Two g 1 u v) :
    Two (fun t => f t * (g t)⁻¹ - 1) 0 0 0 := by
  have k := (a.mul (b.rpow (-1))).add (Two.constant (-1))
  simp only [Real.rpow_neg_one,← sub_eq_add_neg] at k
  convert k using 1 <;> ring

theorem pressure_ratio (a : Two f 1 u v) (b : Two g 1 w r) (c : Two L x y z)
    (p : 2*x+β*γ ≠ 0) {A B C : ℝ}
    (l : Two (fun t => L t * f t ^ 2 + β * f t ^ γ) A B C)
    (j : Two (fun t => L t * g t ^ 2 + β * g t ^ γ) A B C) :
    Two (fun t => f t * (g t)⁻¹ - 1) 0 0 0 := by
  have i := (c.mul a.square).add ((Two.constant β).mul (a.rpow γ))
  have h := (c.mul b.square).add ((Two.constant β).mul (b.rpow γ))
  have q := (i.slope.symm.trans l.slope).trans (h.slope.symm.trans j.slope).symm
  have k : (2*x+β*γ) * (u-w) = 0 := by linarith
  have e := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left p)
  subst w
  have d := (i.twice.unique l.twice).trans (h.twice.unique j.twice).symm
  have m : (2*x+β*γ) * (v-r) = 0 := by linarith
  have t := sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left p)
  subst r
  exact ratio a b

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
