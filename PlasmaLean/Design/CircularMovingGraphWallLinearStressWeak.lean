/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTime

/-! # The scalar second-order equation in distributions on the full time axis -/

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


/-- The displacement test is arbitrary in the full form domain. The first
summand differentiates the scalar mass pairing twice in distributions. -/
def Tested (J : R →L[ℝ] E) (f : ℝ → R) (φ : ℝ → ℝ) : Prop :=
  ∀ h : R, (∫ t, deriv (deriv φ) t * ⟪J (f t),J h⟫ + φ t * Audit.form J (f t) h) = 0

/-- The weak displacement problem posed without an independent velocity state. -/
def Weak (J : R →L[ℝ] E) (x : R) (y : E) (f : ℝ → R) : Prop :=
  f 0 = x ∧ deriv (J ∘ f) 0 = y ∧ Continuous f ∧ ContDiff ℝ 1 (J ∘ f) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → Tested J f φ

/-- Projecting the displacement against a fixed form-domain test. -/
def spatial (J : R →L[ℝ] E) (h : R) : R →L[ℝ] ℝ :=
  innerSL ℝ h - (innerSL ℝ (J h)).comp J

omit [CompleteSpace E] [CompleteSpace R] in
theorem spatial_eq (J : R →L[ℝ] E) (h x : R) : spatial J h x = Audit.form J x h := by
  change ⟪h,x⟫ - ⟪J h,J x⟫ = _
  rw [Audit.form,real_inner_comm x,real_inner_comm (J x)]

/-- A scalar product may be moved inside the time integral. -/
theorem average_inner (p : Continuous φ) (q : HasCompactSupport φ) (c : Continuous f) (h : R) :
    (∫ t, φ t * ⟪f t,h⟫) = ⟪Audit.average φ f,h⟫ := by
  rw [real_inner_comm h]
  change _ = (innerSL ℝ h) (Audit.average φ f)
  rw [← average_map p q c (innerSL ℝ h)]
  simp only [Audit.average,Function.comp_apply,innerSL_apply_apply,smul_eq_mul]
  simp_rw [real_inner_comm h]

/-- Equivalence to the operator representation of a single integrated test. -/
theorem tested_iff (c : Continuous f) (p : ContDiff ℝ 2 φ) (q : HasCompactSupport φ) :
    Tested J f φ ↔ Audit.Represents J (Audit.average φ f) (-J (average (deriv (deriv φ)) f)) := by
  have a : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (p.of_le (by norm_num))
  have b := a.continuous_deriv le_rfl
  have d := J.continuous.comp c
  unfold Tested Audit.Represents
  apply forall_congr'
  intro h
  have m : Integrable (fun t => deriv (deriv φ) t * ⟪J (f t),J h⟫) :=
    average_int b q.deriv.deriv (d.inner continuous_const)
  have n : Integrable (fun t => φ t * Audit.form J (f t) h) := by
    simp_rw [← spatial_eq]
    exact average_int p.continuous q ((spatial J h).continuous.comp c)
  have x := average_inner b q.deriv.deriv d (J h)
  rw [average_map b q.deriv.deriv c J] at x
  have z : (∫ t, φ t * Audit.form J (f t) h) = Audit.form J (Audit.average φ f) h := by
    simp_rw [← spatial_eq]
    exact average_map p.continuous q c (spatial J h)
  rw [integral_add m n,z,inner_neg_left]
  simp only [Function.comp_apply] at x
  rw [x,add_comm,← eq_neg_iff_add_eq_zero]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
