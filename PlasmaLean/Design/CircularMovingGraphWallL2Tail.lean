/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Limits

/-! # Exact spectral cost of successive finite truncations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i j : CurvedFace} {X Y : Map3} {f g : Label}

theorem modes_mono {S T : Finset FaceMode} (le : S ⊆ T) : modes S ⊆ modes T :=
  Finset.union_subset_union le (Finset.image_mono Neg.neg le)

theorem cost_truncate (i : CurvedFace) (f : Label) (S : Finset FaceMode) :
    i.loadHalf (truncate i f S) = ∑ k ∈ modes S, halfWeight k * ‖loadCoeff (weighted i f) k‖^2 := by
  rw [cost,weighted_truncate,tsum_eq_sum (s := modes S) (fun k hk => by simp [coeff_approx,hk])]
  exact Finset.sum_congr rfl fun k hk => by rw [coeff_approx,ite_eq_left hk]

theorem cost_tendsto (h : Half i f) :
    Tendsto (fun S => i.loadHalf (truncate i f S)) atTop (𝓝 (i.loadHalf f)) := by
  simp_rw [cost_truncate]
  rw [cost]
  exact h.hasSum.comp modes_top

theorem weighted_sub (i : CurvedFace) (f g : Label) :
    weighted i (f-g) = weighted i f - weighted i g := by
  funext q
  exact sub_mul _ _ _

theorem cost_increment (i : CurvedFace) (f : Label) {S T : Finset FaceMode} (le : S ⊆ T) :
    i.loadHalf (truncate i f S - truncate i f T) =
      i.loadHalf (truncate i f T) - i.loadHalf (truncate i f S) := by
  rw [cost,weighted_sub,weighted_truncate,weighted_truncate,cost_truncate,cost_truncate,
    ← Finset.sum_sdiff_eq_sub (modes_mono le)]
  have e (k : FaceMode) :
      loadCoeff (approx (weighted i f) S - approx (weighted i f) T) k =
      if k ∈ modes T \ modes S then -loadCoeff (weighted i f) k else 0 := by
    rw [coeff_sub (square_approx _ _) (square_approx _ _),coeff_approx,coeff_approx]
    by_cases hs : k ∈ modes S
    · simp [hs,modes_mono le hs]
    by_cases ht : k ∈ modes T <;> simp [hs,ht]
  rw [tsum_eq_sum (s := modes T \ modes S) (fun k hk => by rw [e,ite_eq_right hk]; simp)]
  exact Finset.sum_congr rfl fun k hk => by rw [e,ite_eq_left hk,norm_neg]

theorem tail_nonneg (h : Half i f) (S : Finset FaceMode) :
    0 ≤ i.loadHalf f - i.loadHalf (truncate i f S) := by
  rw [sub_nonneg,cost_truncate,cost]
  exact h.sum_le_tsum _ (fun k _ => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
