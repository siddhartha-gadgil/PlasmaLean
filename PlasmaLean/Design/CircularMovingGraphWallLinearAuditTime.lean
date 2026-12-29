/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditGenerator

/-! # Time testing of finite energy waves in the operator domain -/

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

variable {φ : ℝ → ℝ}

/-- Time-testing uses compactly supported smooth functions throughout ℝ. -/
def average (φ : ℝ → ℝ) (f : ℝ → R) : R := ∫ t : ℝ, φ t • f t

omit [CompleteSpace R] in
theorem average_int (h : Continuous φ) (k : HasCompactSupport φ) (c : Continuous f) :
    Integrable (fun t => φ t • f t) :=
  (h.smul c).integrable_of_hasCompactSupport k.smul_right

theorem average_map (h : Continuous φ) (k : HasCompactSupport φ) (c : Continuous f)
    (L : R →L[ℝ] E) : average φ (L ∘ f) = L (average φ f) := by
  rw [average,average,← L.integral_comp_comm (average_int h k c)]
  simp only [map_smul,Function.comp_apply]

omit [CompleteSpace R] in
theorem parts (h : ContDiff ℝ 1 φ) (k : HasCompactSupport φ)
    (c : Continuous f) (d : Continuous a) (v : ∀ t, HasDerivAt f (a t) t) :
    average φ a = -average (deriv φ) f := by
  have m : (fun t => fderiv ℝ f t (1:ℝ)) = a := funext fun t => (v t).deriv
  have i := average_int (h.continuous_deriv le_rfl) k.deriv c
  have j := average_int h.continuous k d
  rw [← m] at j ⊢
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f:=φ) (g:=f) (v:=1) i j (average_int h.continuous k c)
      (fun t _ => h.differentiable one_ne_zero t) (fun t _ => (v t).differentiableAt)

def stiffness (J : R →L[ℝ] E) : R →L[ℝ] R :=
  -ContinuousLinearMap.id ℝ R + J.adjoint.comp J

theorem average_velocity (r : Global J x y f g)
    (h : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    average φ g = - J (average (deriv φ) f) := by
  rw [parts h k (J.continuous.comp r.cu) r.cv r.du,
    average_map (h.continuous_deriv le_rfl) k.deriv r.cu]

theorem time_tested (r : Global J x y f g)
    (h : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    Represents J (average φ f) (average (deriv φ) g) := by
  have w := parts h k (J.adjoint.continuous.comp r.cv)
    ((stiffness J).continuous.comp r.cu) r.dv
  rw [average_map h.continuous k r.cu,average_map (h.continuous_deriv le_rfl)
    k.deriv r.cv] at w
  rw [represents_iff,map_neg]
  exact w.symm

/-- Time testing gives the strong equation with A applied to the averaged
displacement on the left and the negative second derivative on the right. -/
theorem time_displacement (r : Global J x y f g)
    (h : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    Represents J (average φ f) (-J (average (deriv (deriv φ)) f)) := by
  have d : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (h.of_le (by norm_num))
  rw [← average_velocity r d k.deriv]
  exact time_tested r (h.of_le (by norm_num)) k

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
