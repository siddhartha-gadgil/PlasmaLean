/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationDiffeomorphism

/-! # Displacement of the inverse and persistence of the fixed vessel -/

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
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

namespace Travel
variable {V : Space → Space} {Φ : Space ≃ₜ Space} {A : Space → ℝ} {K L t : ℝ}

theorem MapAt.inverse (j : MapAt V s Φ) (x : Space) :
    Φ.symm x = x - s • V (Φ.symm x) := by
  have e := j.eval (Φ.symm x)
  rw [Φ.apply_symm_apply] at e
  exact eq_sub_of_add_eq e.symm

theorem MapAt.back (j : MapAt V s Φ) (v : Speed V K) (x : Space) :
    ‖Φ.symm x - x‖ ≤ |s| * K := by
  conv_lhs => rw [j.inverse]
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (v.size _).1 (abs_nonneg _)

theorem MapAt.travel (j : MapAt V s Φ) (v : Speed V K) (x : Space) :
    dist (Φ x) x ≤ |s| * K := by
  rw [dist_eq_norm,j.eval,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (v.size _).1 (abs_nonneg _)

theorem MapAt.step (j : MapAt V s Φ) (v : Speed V K) (k : |s| * K ≤ 1/8)
    (x y : Space) : ‖(x-y) - (Φ x - Φ y)‖ ≤ (1/8)*‖x-y‖ := by
  rw [j.eval,j.eval,
    show x-y-(x+s • V x-(y+s • V y)) = -(s • (V x-V y)) by rw [smul_sub]; abel,
    norm_neg,norm_smul,Real.norm_eq_abs]
  exact ((mul_le_mul_of_nonneg_left (v.lip x y) (abs_nonneg s)).trans_eq
    (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))

theorem MapAt.keep (j : MapAt V s Φ) (u : tsupport V ⊆ W) : Φ '' W = W := by
  have fix (x : Space) (hx : x ∉ W) : Φ x = x := by
    rw [j.eval,image_eq_zero_of_notMem_tsupport (fun e => hx (u e)),smul_zero,add_zero]
  ext y
  constructor
  · rintro ⟨x,z,rfl⟩
    by_contra c
    exact c ((Φ.injective (fix _ c)).symm ▸ z)
  intro c
  refine ⟨Φ.symm y,?_,Φ.apply_symm_apply _⟩
  by_contra n
  have r := (Φ.apply_symm_apply y).symm.trans (fix _ n)
  exact n (r ▸ c)

end Travel

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
