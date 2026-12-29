/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCriterion

/-! # Bounded scalar functionals on measured ranges and their dual extensions -/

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


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bounded scalar functional estimated by the norm of a linear observation
is a continuous linear functional of that observation alone. -/
theorem factor (T : E →L[ℝ] F) (L : E →L[ℝ] ℝ)
    {C : ℝ} (estimate : ∀ x, ‖L x‖ ≤ C * ‖T x‖) :
    ∃ P : F →L[ℝ] ℝ, ‖P‖ ≤ max C 0 ∧ ∀ x, P (T x) = L x := by
  obtain ⟨A,h⟩ := T.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict T.toLinearMap)
  have r (z) : T (A z) = z.val := congrArg Subtype.val (LinearMap.congr_fun h z)
  let f := L.toLinearMap.comp A
  have b (z) : ‖f z‖ ≤ max C 0 * ‖z‖ :=
    (estimate (A z)).trans (by rw [r]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let Q := f.mkContinuous (max C 0) b
  obtain ⟨P,g,t⟩ := exists_extension_norm_eq T.toLinearMap.range Q
  refine ⟨P,t.trans_le (Q.opNorm_le_bound (le_max_right _ _) b),fun x => ?_⟩
  let z := T.toLinearMap.rangeRestrict x
  refine (g z).trans (show L (A z) = L x from ?_)
  have m := estimate (A z - x)
  rw [map_sub,map_sub,r,show z.val = T x from rfl,sub_self,norm_zero,mul_zero] at m
  exact sub_eq_zero.mp (norm_le_zero_iff.mp m)

/-- Split a continuous functional of a pair into the inner (minus) and outer
(plus) tractions for the annular domain. -/
theorem split (T U : E →L[ℝ] F) (L : E →L[ℝ] ℝ)
    {C : ℝ} (estimate : ∀ x, ‖L x‖ ≤ C * ‖(T x,U x)‖) :
    ∃ Q R : F →L[ℝ] ℝ, ∀ x, L x = R (U x) - Q (T x) := by
  obtain ⟨P,_,g⟩ := factor (T.prod U) L estimate
  refine ⟨-(P.comp (ContinuousLinearMap.inl ℝ F F)),
    P.comp (ContinuousLinearMap.inr ℝ F F),fun x => ?_⟩
  change L x = P (0,U x) - -(P (T x,0))
  rw [sub_neg_eq_add,← map_add,← g]
  congr 1
  exact Prod.ext (zero_add _).symm (add_zero _).symm

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
