/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianClassical

/-! # Symmetric Fourier truncation in the half-order norm -/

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
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

def Finite (f : Label) := WallL2.Square f ∧ Summable (bill (loadCoeff f))

variable {f : Label}

theorem trunc_cost (f : Label) (S : Finset FaceMode) :
    halfCost (loadCoeff (WallL2.approx f S)) =
    ∑ k ∈ WallL2.modes S, bill (loadCoeff f) k := by
  rw [halfCost,tsum_eq_sum (s := WallL2.modes S) (fun k hk =>
    by simp [WallL2.coeff_approx,hk])]
  exact Finset.sum_congr rfl fun k hk => by rw [WallL2.coeff_approx,ite_eq_left hk]; rfl

theorem trunc_difference (f : Label) {S T : Finset FaceMode} (le : S ≤ T) :
    halfCost (loadCoeff (WallL2.approx f S) - loadCoeff (WallL2.approx f T)) =
      halfCost (loadCoeff (WallL2.approx f T)) - halfCost (loadCoeff (WallL2.approx f S)) := by
  rw [trunc_cost,trunc_cost,← Finset.sum_sdiff_eq_sub (WallL2.modes_mono le)]
  have e (k : FaceMode) :
      (loadCoeff (WallL2.approx f S) - loadCoeff (WallL2.approx f T)) k =
        if k ∈ WallL2.modes T \ WallL2.modes S then -loadCoeff f k else 0 := by
    rw [Pi.sub_apply,WallL2.coeff_approx,WallL2.coeff_approx]
    by_cases hs : k ∈ WallL2.modes S
    · simp [hs,WallL2.modes_mono le hs]
    by_cases ht : k ∈ WallL2.modes T <;> simp [hs,ht]
  rw [halfCost,tsum_eq_sum (s := WallL2.modes T \ WallL2.modes S)
    (fun k hk => by rw [e,ite_eq_right hk]; simp)]
  exact Finset.sum_congr rfl fun k hk => by rw [e,ite_eq_left hk,norm_neg]; rfl

theorem Finite.tail (h : Finite f) :
    Tendsto (fun S => halfCost (loadCoeff f) - halfCost (loadCoeff (WallL2.approx f S)))
      atTop (𝓝 0) := by
  have m : Tendsto (fun S => halfCost (loadCoeff (WallL2.approx f S))) atTop
      (𝓝 (halfCost (loadCoeff f))) := by
    simp_rw [trunc_cost]
    exact h.2.hasSum.comp WallL2.modes_top
  simpa using m.const_sub (halfCost (loadCoeff f))

theorem Finite.cost (h : Finite f) (S : Finset FaceMode) :
    halfCost (loadCoeff (WallL2.approx f S)) ≤ halfCost (loadCoeff f) := by
  rw [trunc_cost]
  exact h.2.sum_le_tsum _ (fun k _ => bill_nonneg _ _)

theorem fast (g : Label) (S : Finset FaceMode) :
    rapid (loadCoeff (WallL2.approx g S)) :=
  fun n => loadCoeff_summable n (facePoly_real_smooth _ _) (WallL2.periodic S g)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
