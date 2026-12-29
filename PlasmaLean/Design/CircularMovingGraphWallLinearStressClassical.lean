/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressCauchy

/-! # Strong temporal acceleration and the spatial representation problem -/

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


/-- When the displacement is twice continuously differentiable in the mass
space, the spatial equation holds at every time. No derivative is required
in the form norm. -/
theorem strong_iff (a : f 0 = x) (b : deriv (J ∘ f) 0 = y)
    (c : Continuous f) (d : ContDiff ℝ 2 (J ∘ f)) :
    Weak J x y f ↔ ∀ t, Audit.Represents J (f t) (-deriv (deriv (J ∘ f)) t) := by
  have e : ContDiff ℝ 1 (deriv (J ∘ f)) := ContDiff.deriv' (d.of_le (by norm_num))
  have r (t : ℝ) := J.adjoint.hasFDerivAt.comp_hasDerivAt t
    (e.differentiable one_ne_zero t).hasDerivAt
  rw [equivalent]
  simp only [represents_iff,neg_neg]
  constructor
  · exact fun h t => (r t).unique (h.dv t)
  intro law
  exact ⟨a,b,c,e.continuous,fun t => (d.differentiable (by norm_num) t).hasDerivAt,
    fun t => by rw [← law t]; exact r t⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
