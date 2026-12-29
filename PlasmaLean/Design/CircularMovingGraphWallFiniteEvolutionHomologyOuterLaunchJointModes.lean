/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointWeight

/-! # Continuous reconstruction of angular modes with seventh power weights -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

open FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : ℝ → (Plane → ℝ) → ℝ} {t : ℝ}



namespace JointOrbit

theorem modes (a : JointOrbit M L) :
    ∃ A : (E →L[ℝ] ℝ) →L[ℝ] ScalarModes, ∀ T k, A T k = coefficient M T k := by
  obtain ⟨C,c,j⟩ := a.majorant
  have m (T : E →L[ℝ] ℝ) : Summable (fun k => coefficient M T k ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) (j T)
      (tail_summable.mul_left ((C * ‖T‖)^2))
  have h (T : E →L[ℝ] ℝ) : Memℓp (coefficient M T) 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using m T
  let A : (E →L[ℝ] ℝ) →ₗ[ℝ] ScalarModes :=
    { toFun := fun T => ⟨_,h T⟩
      map_add' := fun T S => by
        ext k
        change coefficient M (T+S) k = coefficient M T k + coefficient M S k
        simp [coefficient,mul_add,add_div]
      map_smul' := fun r T => by
        ext k
        change coefficient M (r • T) k = r * coefficient M T k
        change R k 0 ^ 7 * (r * T (M (probe k))) / weight k = _
        unfold coefficient
        ring }
  let D := ∑' k, 1 / R k 0 ^ 4
  have d : 0 ≤ D := tsum_nonneg fun _ => by positivity
  have s (T) : ‖A T‖ ≤ C * √D * ‖T‖ := by
    apply lp.norm_le_of_tsum_le (by norm_num) (by positivity)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
    change (∑' k, coefficient M T k ^ 2) ≤ _
    refine ((m T).tsum_le_tsum (j T) (tail_summable.mul_left ((C * ‖T‖)^2))).trans_eq ?_
    rw [tsum_mul_left]
    change _ * D = _
    simp only [mul_pow,Real.sq_sqrt d]
    ring
  exact ⟨A.mkContinuous _ s,fun _ _ => rfl⟩

end JointOrbit

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
