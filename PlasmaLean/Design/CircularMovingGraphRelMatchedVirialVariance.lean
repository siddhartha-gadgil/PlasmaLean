/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialGain

/-! # Magnetic energy removed equals the variance of translates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

open MaxwellGroup MaxwellGroup.Kernel
variable {U : MaxwellGroup.State}

/-- Averaging by a probability kernel removes exactly the integrated
squared distance of translated Maxwell states from their mean. -/
theorem blend_variance (k : MaxwellGroup.Kernel) (p : k.UnitAt r) (U : MaxwellGroup.State) :
    (∫ x, k.f x * ‖k.blend U - moved x U‖^2) = ‖U‖^2 - ‖k.blend U‖^2 := by
  have h (x : Space) : k.f x * ‖k.blend U - moved x U‖^2 =
      k.f x * (‖k.blend U‖^2 + ‖U‖^2) - 2 * ⟪k.blend U,k.f x • moved x U⟫ := by
    rw [norm_sub_sq_real,moved_norm,real_inner_smul_right]
    ring
  have i : Integrable k.f := k.smooth.continuous.integrable_of_hasCompactSupport k.compact
  have j : Integrable (fun x => ⟪k.blend U,k.f x • moved x U⟫) :=
    (k.blend_int U).const_inner _
  simp_rw [h]
  rw [integral_sub (i.mul_const _) (j.const_mul _), integral_mul_const,p.mass,
    integral_const_mul, integral_inner (k.blend_int U)]
  change 1 * (‖k.blend U‖^2 + ‖U‖^2) - 2 * ⟪k.blend U,k.blend U⟫ = _
  rw [real_inner_self_eq_norm_sq]
  ring

/-- Equality in the energy estimate forces identical translates
throughout the open support of the averaging density. -/
theorem equality_moved (k : MaxwellGroup.Kernel) (p : k.UnitAt r)
    (h : ‖k.blend U‖^2 = ‖U‖^2) (x : Space) (m : 0 < k.f x) :
    k.blend U = moved x U := by
  let g := fun z : Space => k.f z * ‖k.blend U - moved z U‖^2
  have c : Continuous g :=
    k.smooth.continuous.mul ((continuous_const.sub
      (moved_cont.comp (continuous_id.prodMk continuous_const))).norm.pow 2)
  have s : HasCompactSupport g := k.compact.mul_right
  have e : (∫ y, g y) = 0 := by
    rw [show (∫ y, g y) = _ from blend_variance k p U,h,sub_self]
  by_contra j
  exact (c.integral_pos_of_hasCompactSupport_nonneg_ne_zero s
    (fun z => mul_nonneg (p.pos _) (sq_nonneg _))
    (show g x ≠ 0 from (mul_pos m (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr j)))).ne')).ne' e

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
