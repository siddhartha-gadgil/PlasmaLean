/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallEvolutionPhysical

/-! # Integration of a global wave in its natural two Hilbert spaces -/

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

variable {E R : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    {J : R →L[ℝ] E} {x z : R} {y w : E} {f a : ℝ → R} {g d : ℝ → E}

def primitive (x : R) (f : ℝ → R) (t : ℝ) : R := x + ∫ s in (0:ℝ)..t, f s

omit [CompleteSpace R] in
@[simp] theorem primitive_zero (x : R) (f : ℝ → R) : primitive x f 0 = x := by
  simp [primitive]

theorem primitive_rate (x : R) (h : Continuous f) (t : ℝ) :
    HasDerivAt (primitive x f) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_add _

theorem primitive_continuous (x : R) (h : Continuous f) : Continuous (primitive x f) :=
  continuous_iff_continuousAt.mpr fun t => (primitive_rate x h t).continuousAt

theorem derivative_unique {f g h : ℝ → R} (c : Continuous h)
    (p : ∀ t, HasDerivAt f (h t) t) (q : ∀ t, HasDerivAt g (h t) t)
    (e : f 0 = g 0) : f = g := by
  funext t
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => p t) (c.intervalIntegrable 0 t)
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => q t) (c.intervalIntegrable 0 t)
  rw [a,e] at b
  exact sub_left_injective b

/-- Integrating a wave starting at (z,w) gives the wave starting at
(x,y) when J z = y and J* w represents the restoring force. -/
theorem integrated (r : Global J z w f g) (p : J z = y)
    (q : J.adjoint w = -x + J.adjoint (J x)) :
    Global J x y (primitive x f) (primitive y g) := by
  have a (t) := J.hasFDerivAt.comp_hasDerivAt t (primitive_rate x r.cu t)
  have b (t) := J.adjoint.hasFDerivAt.comp_hasDerivAt t (primitive_rate y r.cv t)
  have c (t) : J (f t) = primitive y g t := by
    refine congrFun (derivative_unique r.cv r.du (primitive_rate y r.cv) ?_) t
    rw [r.u_zero,p,primitive_zero]
  have d (t) : J.adjoint (g t) = -primitive x f t + J.adjoint (J (primitive x f t)) := by
    have h : Continuous (fun t => -f t + J.adjoint (J (f t))) := by
      exact r.cu.neg.add (J.adjoint.continuous.comp (J.continuous.comp r.cu))
    refine congrFun (derivative_unique h r.dv
      (fun t => (primitive_rate x r.cu t).neg.add
        (J.adjoint.hasFDerivAt.comp_hasDerivAt t (a t))) ?_) t
    simp only [Pi.add_apply,Pi.neg_apply,Function.comp_apply,r.v_zero,primitive_zero,q]
  exact ⟨primitive_zero _ _,primitive_zero _ _,primitive_continuous _ r.cu,
    primitive_continuous _ r.cv,fun t => (c t) ▸ a t,fun t => (d t) ▸ b t⟩

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
