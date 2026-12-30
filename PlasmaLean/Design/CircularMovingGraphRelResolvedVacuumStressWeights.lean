/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressRow

/-! # Mass bounds for the fourth-moment velocity coefficient at zero temperature -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

namespace ShapeBound
variable {a : Preparation} {c : ℝ} (x : Zone a c 1)

theorem cold_weights (D : Matched.Seed) :
    W₂ D 0 = R₂ D.law D.mass 0 / D.mass := by
  simp only [W₂,R₂,radiusMoment,radial2,reciprocal,Collision.H,zero_smul,norm_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,Real.sqrt_sq D.mass_pos.le,
    integral_const_mul]
  ring

theorem weight_range {d t e mD mT mE : ℝ}
    (hd : 0 < d) (ht : 0 < t) (he : 0 < e)
    (u : 1875000 < mT) (v : 510 < mE) (r : 1875000 < mD) :
    ((d/mD+t/mT)/2-e/mE)/((d+t)/2+e) - (1/mD-1/mE) ∈ Ioo (-0.00001:ℝ) 0.002 := by
  have i : 0 < mT := by linarith
  have j : 0 < mD := by linarith
  have k : 0 < mE := by linarith
  have m : 0 < (d+t)/2+e := by positivity
  have c : 1/mD < 1/1875000 := one_div_lt_one_div_of_lt (by norm_num) r
  have b : 1/mE < 1/510 := one_div_lt_one_div_of_lt (by norm_num) v
  have a := div_pos hd j
  have f := div_pos ht i
  have g := div_pos he k
  ring_nf at a f g
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ m]
    have h := mul_lt_mul_of_pos_right c m
    have n := mul_pos (div_pos one_pos k) (half_pos (add_pos hd ht))
    simp only [div_mul_eq_mul_div,one_mul] at h n
    ring_nf at h n ⊢
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ m]
    have h := mul_lt_mul_of_pos_right b m
    have n := mul_pos (div_pos one_pos j) m
    have l := div_lt_div_of_pos_left hd (by norm_num) r
    have p := div_lt_div_of_pos_left ht (by norm_num) u
    ring_nf at l p
    simp only [div_mul_eq_mul_div,one_mul] at h n
    ring_nf at h n ⊢
    linarith

theorem cold_deviator :
    Z₂ (calibrated x) 0 - ZB (calibrated x) 0 ∈ Ioo (-0.00001:ℝ) 0.002 := by
  let b := calibrated x
  rw [cold_ZB,Z₂,cold_weights,cold_weights,cold_weights]
  exact weight_range (b.D.R₂_pos 0) (b.T.R₂_pos 0) (b.E.R₂_pos 0)
    mass_bounds.2.2.2.1 mass_bounds.1 mass_bounds.2.2.1

end ShapeBound

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
