/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressRecovery

/-! # A pointwise equation at every time under mass-space regularity alone -/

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


/-- The classical regime needs no auxiliary form-continuity assumption.
It follows from the equation in either direction. -/
theorem mass_iff (inj : Function.Injective J) (d : ContDiff ℝ 2 (J ∘ f)) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → Tested J f φ) ↔
    ∀ t, Audit.Represents J (f t) (-deriv (deriv (J ∘ f)) t) := by
  constructor
  · intro h
    have c := recovered_cont d (recovered inj d h)
    exact (strong_iff rfl rfl c d).mp
      ⟨rfl,rfl,c,d.of_le (by norm_num),h⟩
  intro h
  have c := recovered_cont d (by
    intro t
    have q := represents_iff.mp (h t)
    rw [neg_neg] at q
    rw [map_sub,q]
    abel)
  exact ((strong_iff rfl rfl c d).mpr h).2.2.2.2

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
