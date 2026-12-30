/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressTimePair

/-! # The weak equation for C² mass trajectories recovers continuity in the form domain -/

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


/-- Testing only against J* y already suffices when the mass trajectory is
C². Such tests see a continuous scalar displacement pairing from the outset. -/
theorem recovered (inj : Function.Injective J) (d : ContDiff ℝ 2 (J ∘ f))
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → Tested J f φ)
    (t : ℝ) :
    f t = J.adjoint (J (f t) - deriv (deriv (J ∘ f)) t) := by
  apply inj
  apply ext_inner_right ℝ
  intro y
  have c : Continuous (fun s => Audit.form J (f s) (J.adjoint y)) := by
    simp only [Audit.form,ContinuousLinearMap.adjoint_inner_right]
    exact (d.continuous.inner continuous_const).sub (d.continuous.inner continuous_const)
  have e := scalar_test d c (J (J.adjoint y)) (fun φ a k => h φ a k (J.adjoint y)) t
  rw [← ContinuousLinearMap.adjoint_inner_right J,
    ← ContinuousLinearMap.adjoint_inner_right J _ y,ContinuousLinearMap.adjoint_inner_left,
    inner_sub_left]
  unfold Audit.form at e
  linarith

theorem recovered_cont (d : ContDiff ℝ 2 (J ∘ f))
    (e : ∀ t, f t = J.adjoint (J (f t) - deriv (deriv (J ∘ f)) t)) :
    Continuous f := by
  have b : ContDiff ℝ 1 (deriv (J ∘ f)) := ContDiff.deriv' (d.of_le (by norm_num))
  exact (J.adjoint.continuous.comp (d.continuous.sub (b.continuous_deriv le_rfl))).congr
    (fun t => (e t).symm)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
