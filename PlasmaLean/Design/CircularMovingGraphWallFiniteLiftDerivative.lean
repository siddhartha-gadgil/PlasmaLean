/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftInterpolation

/-! # Control of the angular differential by the first absolute moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace FiniteLift


variable {f : Label}

theorem wave_change (k : FaceMode) (x y : Plane) :
    ‖faceWave k x - faceWave k y‖ ≤ Frequency.R k 0 * ‖x-y‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => faceWave_diff k q) _ convex_univ (mem_univ y) (mem_univ x)
  intro q _
  simpa only [norm_iteratedFDeriv_one,pow_one] using faceWave_bound k 1 q

theorem Regular.series (u : Regular f) (q : Plane) :
    HasSum (fun k => loadCoeff f k * faceWave k q) (f q : ℂ) := by
  obtain ⟨x,rfl⟩ := u.represent
  simp only [loadCoeff_synthesis (by norm_num : 4 ≤ 6),synthesis_complex]
  exact (harmonicTerm_sum (by norm_num : 4 ≤ 6) x q).hasSum

theorem Regular.value (u : Regular f) (q : Plane) : ‖f q‖ ≤ size 1 f := by
  have h := u.series q
  rw [←Complex.norm_real,←h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  apply h.summable.norm.tsum_le_tsum _ (u.summable (by norm_num : 1 ≤ 7))
  intro k
  rw [norm_mul,faceWave_norm,mul_one,pow_one]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le ..)

theorem Regular.change (u : Regular f) (x y : Plane) :
    ‖f x - f y‖ ≤ size 1 f * ‖x-y‖ := by
  have h := (u.series x).sub (u.series y)
  rw [←Complex.norm_real,Complex.ofReal_sub,←h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  unfold size
  rw [←tsum_mul_right]
  apply h.summable.norm.tsum_le_tsum _ ((u.summable (by norm_num : 1 ≤ 7)).mul_right _)
  intro k
  simp only [←mul_sub,norm_mul,pow_one]
  exact (mul_le_mul_of_nonneg_left (wave_change k x y) (norm_nonneg _)).trans_eq
    (by ring)

theorem Regular.derivative (u : Regular f) (q : Plane) :
    ‖fderiv ℝ f q‖ ≤ size 1 f :=
  norm_fderiv_le_of_lipschitz ℝ (x₀:=q) (C:=⟨size 1 f,size_nonneg _ _⟩)
    (lipschitzWith_iff_norm_sub_le.mpr u.change)


end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
