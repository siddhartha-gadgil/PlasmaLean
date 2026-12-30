/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSix

/-! # The two scalar six-species identities at each point of the launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}

open Average InnerProductSpace
variable {q P Rₘ C : ℝ} {j : Space} {S : Space →ₗ[ℝ] Space}
  {a : Preparation} {c N : ℝ} {z : Zone a c N}
  {f : Flight.Species.Seed (charges q)}


theorem pair_slot (b : Space → ℝ) (q : ℝ) (x : Space) (i : Fin 6) :
    (∫ p, b p * pair q x x i p) = charges q i * vv (masses i) x b := by
  rw [vv,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [pair,sq,mul_left_comm]

theorem field_slot (b : Space → ℝ) (q : ℝ) (x : Space) (i : Fin 6) :
    (∫ p, b p * fieldTest q x i p) = charges q i ^ 2 * vh (masses i) x b := by
  rw [vh,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [fieldTest,mul_left_comm]

theorem diagonal (h : Prepared z q l P Rₘ C j S f) (p : 0 < l) (e : Space) :
    test f.val (pair q e e) =
      q * (isotropic (calibrated z) l P S * ‖e‖^2 + Z₂ (calibrated z) l * ⟪S e,e⟫) := by
  rw [three h (pair_cont q e e),pair_slot,pair_slot,pair_slot,← profile_vv _ q P S j e p]
  simp only [show charges q 0 = q from rfl,show charges q 1 = q from rfl,
    show charges q 2 = -q from rfl,mul_neg,mul_add,neg_mul,sub_eq_add_neg]
  rfl


theorem field (h : Prepared z q l P Rₘ C j S f) (p : 0 < l) (e : Space) :
    test f.val (fieldTest q e) = q * ZB (calibrated z) l * ⟪j,e⟫ := by
  rw [three h (fieldTest_cont q e),field_slot,field_slot,field_slot,
    ← profile_vh _ P q S j e p]
  simp only [show charges q 0 = q from rfl,show charges q 1 = q from rfl,
    show charges q 2 = -q from rfl,mul_add,neg_sq]
  rfl

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
