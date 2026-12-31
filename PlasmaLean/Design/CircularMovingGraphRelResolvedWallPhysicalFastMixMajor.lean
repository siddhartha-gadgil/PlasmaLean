/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixSlope

/-! # Cancellation of the spatial interpolation derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open Pulse.Exterior
namespace Streaming
variable {R C h A Q B t : ℝ} {S : Finset Space} {g : Space → Space → ℝ}
    {Y : Space → Pulse.Exterior.Profile} {x p : Space}
    (m : Mesh R h S g C)
    (sm : ∀ j i, ContDiff ℝ 1 (Y j i))

def variations (S : Finset Space) (g : Space → Space → ℝ)
    (Y : Space → Pulse.Exterior.Profile) (t : ℝ) (x : Space) :=
  ∑ j ∈ S, ‖fderiv ℝ (g j) x‖ • (fun y => ‖(value (Y j) t - value (Y x) t) y‖)

theorem variations_pos (Y : Space → Pulse.Exterior.Profile) (x : Space) (y : Species.Momentum) :
    0 ≤ variations S g Y t x y := by
  simp only [variations,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

include m in
theorem spread (v : Space) (k : ‖v‖ ≤ 1) (y : Species.Momentum)
    (j : R+1 ≤ ‖x‖ → value (Y x) t y = 0) :
    ‖∑ z ∈ S, fderiv ℝ (g z) x v * value (Y z) t y‖ ≤ variations S g Y t x y := by
  have q : (∑ z ∈ S, fderiv ℝ (g z) x v) * value (Y x) t y = 0 := by
    rcases lt_or_ge ‖x‖ (R+1) with a|a
    · rw [cancel m a,zero_mul]
    rw [j a,mul_zero]
  rw [← sub_zero (∑ z ∈ S, _),← q,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [variations,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (((fderiv ℝ (g z) x).le_opNorm v).trans
    (mul_le_of_le_one_right (norm_nonneg _) k)) (norm_nonneg _)

include m in
theorem response (i : Fin 6) (q : Space) (v : 0 ≤ B)
    (b : ∀ z i p, ‖fderiv ℝ (fun u => Y z i (t,u)) p‖ ≤ B) :
    ‖∑ z ∈ S, g z x * fderiv ℝ (fun u => Y z i (t,u)) p q‖ ≤ B * ‖q‖ := by
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_of_le_one_left (mul_nonneg v (norm_nonneg q)) (m.sum x)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [norm_mul,Real.norm_of_nonneg (m.sign _ hz _)]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ (fun u => Y z i (t,u)) p).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right (b _ _ _) (norm_nonneg _))) (m.sign _ hz _)

include m sm in
theorem point (u : RadialTrial (mix S g Y)) (e : ℝ) (D H : Flight.Field)
    (b₀ : 0 ≤ B) (b : ∀ z i p, ‖fderiv ℝ (fun u => Y z i (t,u)) p‖ ≤ B)
    (d : ∀ x, ‖D.val t x‖ ≤ A) (y : Species.Momentum)
    (j : R+1 ≤ ‖x‖ → value (Y x) t y = 0) :
    ‖drag (mix S g Y) masses (charges e) D H t (x,y)‖ ≤
      variations S g Y t x y + B * (‖charges e‖ * |A|) := by
  rcases y with ⟨i,p⟩
  rw [u.magnetic_free,slope m sm u,Finset.sum_add_distrib,norm_neg]
  refine (norm_add_le ..).trans (add_le_add
    (spread m _ (Average.V_bound (masses_pos i) p) (i,p) j)
    ((response m i _ b₀ b).trans (mul_le_mul_of_nonneg_left ?_ b₀)))
  rw [norm_smul]
  exact mul_le_mul (norm_le_pi_norm _ _) ((d x).trans (le_abs_self _))
    (norm_nonneg _) (norm_nonneg _)

end Streaming

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
