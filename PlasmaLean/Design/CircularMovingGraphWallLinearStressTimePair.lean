/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressClassical

/-! # A continuous scalar mass pairing recovers the force at all times -/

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


omit [CompleteSpace E] in
theorem parts_twice (d : ContDiff ℝ 2 g) (p : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
    average φ (deriv (deriv g)) = average (deriv (deriv φ)) g := by
  have h : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (d.of_le (by norm_num))
  have a : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (p.of_le (by norm_num))
  rw [parts (p.of_le (by norm_num)) k h.continuous (h.continuous_deriv le_rfl)
    (fun t => (h.differentiable one_ne_zero t).hasDerivAt),
    parts a k.deriv d.continuous h.continuous
      (fun t => (d.differentiable (by norm_num) t).hasDerivAt),neg_neg]

theorem scalar_test {u : ℝ → ℝ} (d : ContDiff ℝ 2 g) (c : Continuous u) (y : E)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, deriv (deriv φ) t * ⟪g t,y⟫ + φ t * u t) = 0) (t : ℝ) :
    ⟪deriv (deriv g) t,y⟫ + u t = 0 := by
  have b : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (d.of_le (by norm_num))
  have a := b.continuous_deriv le_rfl
  let f (r : ℝ) := ⟪deriv (deriv g) r,y⟫ + u r
  have e : Continuous f := (a.inner continuous_const).add c

  have z : HasDerivAt (fun _ : ℝ => (0:ℝ)) (f t) t := by
    apply fundamental (a := f) continuous_const e _ t
    intro φ p k
    have p₂ : ContDiff ℝ 2 φ := p.of_le (by simp)
    have r : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (p₂.of_le (by norm_num))
    have j := r.continuous_deriv le_rfl
    have q := h φ p k
    have l : Integrable (fun s => φ s * u s) := average_int p.continuous k c
    have m : Integrable (fun s => deriv (deriv φ) s * ⟪g s,y⟫) :=
      average_int j k.deriv.deriv (d.continuous.inner continuous_const)
    have n : Integrable (fun s => φ s * ⟪deriv (deriv g) s,y⟫) :=
      average_int p.continuous k (a.inner continuous_const)
    rw [integral_add m l,average_inner j k.deriv.deriv d.continuous,
      ← parts_twice d p₂ k,← average_inner p.continuous k a] at q
    simp only [Audit.average,smul_zero,integral_zero,neg_zero]
    simp only [smul_eq_mul,f,mul_add]
    rw [integral_add n l]
    exact q
  exact z.unique (hasDerivAt_const t 0)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
