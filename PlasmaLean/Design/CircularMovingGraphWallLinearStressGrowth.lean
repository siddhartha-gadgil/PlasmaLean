/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressCauchy

/-! # Linear mass-norm growth and exact neutral directions -/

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


/-- Time growth in the mass space for a solution of the second-order equation. -/
theorem growth (m : ‖J‖ ≤ 1) (h : Weak J x y f) (t : ℝ) :
    ‖J (f t)‖ ≤ ‖J x‖ + |t| * √(‖y‖^2 + (‖x‖^2 - ‖J x‖^2)) := by
  have r := converse h
  have b := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (r.du a).hasDerivWithinAt)
    (C := √(‖y‖^2 + (‖x‖^2 - ‖J x‖^2))) (by
      intro a _
      apply Real.le_sqrt_of_sq_le
      rw [← r.energy a]
      have q : ‖J (f a)‖ ≤ ‖f a‖ := (J.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) m)
      exact le_add_of_nonneg_right (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) q _)))
    (mem_univ 0) (mem_univ t)
  simp only [h.1,sub_zero,Real.norm_eq_abs] at b
  rw [mul_comm,add_comm]
  simpa only [sub_add_cancel] using (norm_add_le (J (f t)-J x) (J x)).trans (add_le_add_left b ‖J x‖)

/-- An isometric direction of the contractive inclusion lies in the form kernel. -/
theorem free (m : ‖J‖ ≤ 1) (h : ‖x‖^2 = ‖J x‖^2) : J.adjoint (J x) = x := by
  have b : ‖J.adjoint (J x)‖ ≤ ‖J x‖ :=
    (J.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (by simpa using m))
  have e := pow_le_pow_left₀ (norm_nonneg _) b 2
  have a : ‖J.adjoint (J x)-x‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (J.adjoint (J x)-x)]))

/-- Launch a zero displacement with any velocity of zero potential energy. -/
theorem neutral (m : ‖J‖ ≤ 1) (h : ‖x‖^2 = ‖J x‖^2) :
    Weak J 0 (J x) (fun t => t • x) := by
  apply forward (g := fun _ => J x)
  refine ⟨zero_smul ℝ x,rfl,by fun_prop,continuous_const,?_,?_⟩
  · intro t
    simpa using (hasDerivAt_id' t).smul_const (J x)
  intro t
  simp only [map_smul,free m h,neg_add_cancel]
  exact hasDerivAt_const t _

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
