/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressConverse

/-! # Existence, uniqueness and the full solution formula for weak displacements -/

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

namespace Stress
open Audit


variable {E R : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    {J : R →L[ℝ] E} {x z : R} {y w : E} {f a : ℝ → R} {g d : ℝ → E}

variable {φ : ℝ → ℝ}


/-- The first and second components of the group are exactly the displacement
and its physical derivative. -/
theorem weak_iff (r : WaveGroup J) :
    Weak J x y f ↔ ∀ t, r.run t (x,y) = (f t,deriv (J ∘ f) t) :=
  equivalent.trans (r.solve _ _ _ _)

/-- Existence and uniqueness in C(V) with a C¹ mass-space displacement, using
only the stated second-order distributional equation. -/
theorem cauchy (r : WaveGroup J) (x : R) (y : E) :
    ∃! f : ℝ → R, Weak J x y f := by
  have b := (r.solve x y (fun t => (r.run t (x,y)).1)
    (fun t => (r.run t (x,y)).2)).mpr (fun _ => rfl)
  refine ⟨_,forward b,fun u h => ?_⟩
  funext t
  exact congrArg Prod.fst ((weak_iff r).mp h t).symm

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
