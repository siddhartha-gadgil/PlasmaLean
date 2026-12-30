/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressWeak
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressConstant

/-! # Equivalence of the scalar weak Cauchy problem and the two-component group -/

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


/-- The first-order evolution gives the scalar weak equation with only two
continuous derivatives of the time test. -/
theorem tested (h : Global J x y f g) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    Tested J f φ :=
  (tested_iff h.cu c k).mpr (time_displacement h c k)

/-- The physical velocity is recovered by differentiation of the mass-space
displacement. -/
theorem velocity (h : Global J x y f g) : deriv (J ∘ f) = g :=
  funext fun t => (h.du t).deriv

theorem forward (h : Global J x y f g) : Weak J x y f := by
  refine ⟨h.u_zero,by rw [velocity h,h.v_zero],h.cu,?_,fun φ c k =>
    tested h (c.of_le (by simp)) k⟩
  rw [contDiff_one_iff_deriv,velocity h]
  exact ⟨fun t => (h.du t).differentiableAt,h.cv⟩

/-- The second derivative transfers to the velocity by one integration by
parts. This step does not assume a strong derivative of the velocity itself. -/
theorem velocity_test (c : Continuous f) (d : Continuous g)
    (v : ∀ t, HasDerivAt (J ∘ f) (g t) t)
    (p : ContDiff ℝ 2 φ) (q : HasCompactSupport φ) (h : Tested J f φ) :
    Audit.Represents J (Audit.average φ f) (Audit.average (deriv φ) g) := by
  have a : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (p.of_le (by norm_num))
  rw [parts a q.deriv (J.continuous.comp c) d v,
    average_map (a.continuous_deriv le_rfl) q.deriv.deriv c J]
  exact (tested_iff c p q).mp h

/-- Conversely the compactly supported smooth scalar tests imply the strong
derivative identity for the adjoint image of the velocity. -/
theorem converse (h : Weak J x y f) : Global J x y f (deriv (J ∘ f)) := by
  obtain ⟨u,v,c,d,p⟩ := h
  obtain ⟨m,n⟩ := contDiff_one_iff_deriv.mp d
  have w (t : ℝ) := (m t).hasDerivAt
  refine ⟨u,v,c,n,w,fun t => ?_⟩
  refine fundamental (J.adjoint.continuous.comp n) ((stiffness J).continuous.comp c) ?_ t
  intro φ e q
  have e' := e.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
  have b := velocity_test c n w e' q (p φ e q)
  rw [average_map e.continuous q c (stiffness J),
    average_map (e.continuous_deriv (by simp)) q.deriv n J.adjoint]
  rw [represents_iff,map_neg] at b
  exact b.symm

/-- No hidden first-order regularity hypothesis is needed. -/
theorem equivalent : Weak J x y f ↔ Global J x y f (deriv (J ∘ f)) :=
  ⟨converse,forward⟩

/-- The scalar weak solution also satisfies the equation for every compactly
supported C² temporal test. -/
theorem twice (h : Weak J x y f) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    Tested J f φ := tested (converse h) c k

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
