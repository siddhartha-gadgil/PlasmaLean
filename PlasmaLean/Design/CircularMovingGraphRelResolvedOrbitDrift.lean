/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitIdentity

/-! # Uniform derivative estimate for the corrected radial coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit

namespace Collar

variable {B : Space → Space} (k : Collar B)
variable {x v p : Space} {ℓ Q P V T a b t : ℝ}


theorem adjustment (Q : ℝ) (i : x ∈ k.Ω) (m : ‖p‖ ≤ P) :
    |k.adjusted Q x p - k.h x| ≤ P / |Q| * k.A := by
  rw [adjusted,add_sub_cancel_left,abs_mul,abs_inv]
  calc
    _ ≤ |Q|⁻¹ * (P * k.A) := mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm ..).trans (mul_le_mul m (k.size _ i)
        (norm_nonneg _) ((norm_nonneg _).trans m))) (by positivity)
    _ = _ := by ring

theorem radial_bound (i : x ∈ k.Ω) (s : ‖v‖ ≤ V) :
    |⟪v,B x⟫ * ⟪B x,k.g x⟫ / ‖B x‖^2| ≤ k.G * V * |k.h x| := by
  have b := norm_pos_iff.mpr (k.nonzero x i)
  rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos b)]
  apply (div_le_iff₀ (sq_pos_of_pos b)).mpr
  have g := (abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right s (norm_nonneg (B x)))
  apply (mul_le_mul g (k.tangent x i) (abs_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans s) b.le)).trans_eq
  ring

theorem residual (Q : ℝ) (i : x ∈ k.Ω) (s : ‖v‖ ≤ V) (m : ‖p‖ ≤ P) :
    |Q⁻¹ * ⟪p,fderiv ℝ (corrector B k.g) x v⟫| ≤ P / |Q| * k.C * V := by
  have n := (norm_nonneg _).trans m
  rw [abs_mul,abs_inv]
  have u := ((fderiv ℝ (corrector B k.g) x).le_opNorm v).trans
      (mul_le_mul (k.slope x i) s (norm_nonneg _) k.nonnegC)
  calc
    _ ≤ |Q|⁻¹ * (P * (k.C * V)) := mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm ..).trans (mul_le_mul m u (norm_nonneg _) n)) (by positivity)
    _ = _ := by ring

theorem radial_le (Q : ℝ) (i : x ∈ k.Ω) (m : ‖p‖ ≤ P) :
    |k.h x| ≤ |k.adjusted Q x p| + P / |Q| * k.A := by
  calc
    _ ≤ |k.adjusted Q x p| + |k.adjusted Q x p - k.h x| := by
      rw [abs_sub_comm]
      simpa only [add_sub_cancel] using
        (abs_add_le (k.adjusted Q x p) (k.h x - k.adjusted Q x p))
    _ ≤ _ := add_le_add le_rfl (k.adjustment _ i m)

theorem estimate (Q : ℝ) (i : x ∈ k.Ω) (s : ‖v‖ ≤ V) (m : ‖p‖ ≤ P) :
    |k.drift Q x v p| ≤ k.G * V * |k.adjusted Q x p| +
      (k.G * V * (P / |Q| * k.A) + P / |Q| * k.C * V) := by
  rw [drift,← add_assoc,← mul_add]
  exact (abs_add_le ..).trans (add_le_add ((k.radial_bound i s).trans
    (mul_le_mul_of_nonneg_left (k.radial_le _ i m)
      (mul_nonneg k.nonnegG ((norm_nonneg _).trans s)))) (k.residual Q i s m))

end Collar

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
