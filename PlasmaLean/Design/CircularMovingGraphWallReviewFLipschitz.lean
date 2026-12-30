/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFTangency

/-! # Bounded support and global Lipschitz regularity after reflection -/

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

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {L : ℝ≥0} {b : Space → Space}

theorem Tangent.lipschitz (h : Tangent L b) : LipschitzWith (3*L) (flip b) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have d : ↑L * ‖x-y‖ ≤ ↑(3*L) * ‖x-y‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    norm_num
    linarith [L.coe_nonneg]
  rcases le_or_gt 0 (x 2) with p|p <;> rcases le_or_gt 0 (y 2) with q|q
  · rw [flip,flip,ite_eq_left p,ite_eq_left q]
    exact (h.lip.norm_sub_le p q).trans d
  · exact h.across p q
  · rw [norm_sub_rev,norm_sub_rev x]
    exact h.across q p
  · rw [flip,flip,ite_eq_right (not_le.mpr p),ite_eq_right (not_le.mpr q),
      ← map_sub,mirror.norm_map]
    have px : mirror x ∈ Hbar := by change 0 ≤ mirror x 2; simp [p.le]
    have qy : mirror y ∈ Hbar := by change 0 ≤ mirror y 2; simp [q.le]
    have e := h.lip.norm_sub_le px qy
    rw [← map_sub,mirror.norm_map] at e
    exact e.trans d

theorem flip_compact {B : Set Space} (k : IsCompact B)
    (a : ∀ x ∈ Hbar, b x ≠ 0 → x ∈ B) : HasCompactSupport (flip b) := by
  apply HasCompactSupport.of_support_subset_isCompact (k.union (k.image mirror.continuous))
  intro x hx
  by_cases p : 0 ≤ x 2
  · exact Or.inl (a x p (by simpa [Function.mem_support,flip,p] using hx))
  · have n : mirror x ∈ Hbar := by change 0 ≤ mirror x 2; simp [(not_le.mp p).le]
    exact Or.inr ⟨mirror x,a _ n (by simpa [Function.mem_support,flip,p] using hx),mirror_mirror x⟩

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
