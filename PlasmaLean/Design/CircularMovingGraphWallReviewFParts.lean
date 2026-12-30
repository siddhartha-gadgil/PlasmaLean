/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFBase

/-! # The distributional divergence of a Lipschitz vector field -/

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

variable {b : Space → Space} {L : ℝ≥0} {φ : Space → ℝ}

theorem div_measurable (b : Space → Space) : Measurable (fieldDiv b) :=
  Mollify.trace.continuous.measurable.comp (measurable_fderiv ℝ b)

theorem div_bound (p : LipschitzWith L b) (x : Space) :
    ‖fieldDiv b x‖ ≤ ‖Mollify.trace‖ * L :=
  (Mollify.trace.le_opNorm (fderiv ℝ b x)).trans
    (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ p) (norm_nonneg _))

theorem test_lip (c : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    ∃ M : ℝ≥0, LipschitzWith M φ := by
  obtain ⟨C,h⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv one_ne_zero)
  exact ⟨⟨C,(norm_nonneg _).trans (h 0)⟩,
    lipschitzWith_of_nnNorm_fderiv_le (c.differentiable one_ne_zero) (fun x => h x)⟩

theorem tested_compact (k : HasCompactSupport φ) (b : Space → Space) :
    HasCompactSupport (fun x => fderiv ℝ φ x (b x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (k.fderiv ℝ).isCompact
  intro x hx
  apply subset_closure
  intro h
  exact hx (by simp [h])

/-- Differentiability of b is needed only almost everywhere. -/
theorem parts (p : LipschitzWith L b) (c : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    (∫ x, φ x * fieldDiv b x) = ∫ x, -fderiv ℝ φ x (b x) := by
  let P := fun j : Fin 3 => (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
  let f := fun j => P j ∘ b
  let A := fun j x => lineDeriv ℝ (f j) x (coordVec j) * φ x
  let B := fun j x => fderiv ℝ φ x (-coordVec j) * f j x
  have hf (j) := (P j).lipschitzWith.comp p
  obtain ⟨_,l⟩ := test_lip c k
  have ia (j) : Integrable (A j) := by
    exact ((hf j).locallyIntegrable_lineDeriv (coordVec j)
      ).integrable_smul_right_of_hasCompactSupport c.continuous k
  have ib (j) : Integrable (B j) := by
    have g : Continuous (fun x => fderiv ℝ φ x (-coordVec j)) :=
      (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (g.mul (hf j).continuous).integrable_of_hasCompactSupport
      ((tested_compact k (fun _ => -coordVec j)).mul_right)
  have eq (j) : (∫ x, A j x) = ∫ x, B j x := by
    have e := (hf j).integral_lineDeriv_mul_eq (μ := volume) l k (coordVec j)
    apply e.trans
    exact integral_congr_ae (ae_of_all _ fun x => by
      simp only [(c.differentiable one_ne_zero x).lineDeriv_eq_fderiv]; rfl)
  calc
    _ = ∫ x, ∑ j, A j x := by
      refine integral_congr_ae ?_
      filter_upwards [p.ae_differentiableAt (μ := volume)] with x dx
      simp only [A,f,fieldDiv,divOp,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [((P j).differentiableAt.comp x dx).lineDeriv_eq_fderiv,
        fderiv_comp x (P j).differentiableAt dx,(P j).fderiv,mul_comm]
      rfl
    _ = ∫ x, ∑ j, B j x := by
      rw [integral_finsetSum _ (fun j _ => ia j),integral_finsetSum _ (fun j _ => ib j)]
      exact Finset.sum_congr rfl fun j _ => eq j
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hx : ∑ j, f j x • coordVec j = b x := by
        ext j
        fin_cases j <;> simp [f,P,coordVec,Fin.sum_univ_three]
      conv_rhs => dsimp only; rw [← hx,map_sum]
      simp [B,Finset.sum_neg_distrib,mul_comm]

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
