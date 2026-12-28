/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdmissible

/-! # An exit estimate from a higher Fourier bound on the two heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

open FiniteLift

/-- Extra control of the Fourier tail is used only for a strong norm
exit test. It is not a hypothesis of the finite energy minimum. -/
structure SmoothLabel (f : Label) : Prop extends FiniteLift.Regular f where
  high₁₃ : Summable (fun k => Frequency.R k 0 ^ 13 * ‖loadCoeff f k‖)

theorem SmoothLabel.bound {f : Label} (m : SmoothLabel f) :
    size 7 f ^ 2 ≤ size 13 f * size 1 f := by
  apply le_of_tendsto (m.high.hasSum.pow 2)
  filter_upwards with S
  refine (FiniteLift.midpoint S (summand_nonneg 7 f) (summand_nonneg 13 f)
    (summand_nonneg 1 f) (fun _ => by ring)).trans ?_
  exact mul_le_mul (m.high₁₃.sum_le_tsum S (fun _ _ => summand_nonneg ..))
    ((m.summable (by norm_num : 1 ≤ 7)).sum_le_tsum S (fun _ _ => summand_nonneg ..))
    (Finset.sum_nonneg fun _ _ => summand_nonneg ..) (size_nonneg ..)

theorem fifth (i : CurvedFace) :
    ∃ K ≥ (0:ℝ), ∀ f, SmoothLabel f →
      size 7 f ^ 5 ≤ K * size 13 f ^ 3 * weightedRow i f f := by
  obtain ⟨K,k,w⟩ := cubic_row i
  refine ⟨K,k,fun f m => ?_⟩
  have y := weightedRow_nonneg i f
  have t := size_nonneg 13 f
  rcases (size_nonneg 7 f).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide)]
    positivity
  apply (mul_le_mul_iff_right₀ h).mp
  calc
    _ = (size 7 f ^ 2) ^ 3 := by ring
    _ ≤ (size 13 f * size 1 f) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) m.bound _
    _ = size 13 f ^ 3 * size 1 f ^ 3 := by ring
    _ ≤ size 13 f ^ 3 * (K * size 7 f * weightedRow i f f) :=
      mul_le_mul_of_nonneg_left (w f m.toRegular) (by positivity)
    _ = _ := by ring

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
