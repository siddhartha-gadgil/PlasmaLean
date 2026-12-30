/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSeed

/-! # Smooth positive relativistic radial coefficients through the cold limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species

namespace Seed

variable (a : Seed)

theorem smooth_reciprocal :
    ContDiff ℝ ∞ (fun p : ℝ × Space => reciprocal a.mass p.1 p.2) := by
  have m := a.mass_pos
  have g : ContDiff ℝ ∞ (fun p : ℝ × Space => ‖p.1 • p.2‖^2) :=
    ContDiff.norm_sq ℝ (contDiff_fst.smul contDiff_snd)
  unfold reciprocal Collision.H
  exact ((contDiff_const.add g).sqrt (fun _ => by positivity)).inv
    (fun _ => by positivity)

theorem smooth_moment (n : ℕ) :
    ContDiff ℝ ∞ (fun l => radiusMoment a.law (reciprocal a.mass l) (2*n)) := by
  let := a.prob
  let g := fun (l : ℝ) (u : Space) => reciprocal a.mass l u * ‖u‖^(2*n)
  have z : ContDiff ℝ ∞ (Function.uncurry g) := by
    simp only [g,pow_mul]
    exact a.smooth_reciprocal.mul ((ContDiff.norm_sq ℝ contDiff_snd).pow n)
  have h := ContDiff.parametric_integral (μ:=a.law) a.packet.k subset_rfl
    (measure_ne_top _ _) z
  rw [Measure.restrict_eq_self_of_ae_mem a.lives] at h
  exact h

theorem smooth_R : ContDiff ℝ ∞ (R a.law a.mass) := by
  unfold R
  exact (a.smooth_moment 1).div_const _

theorem smooth_R₂ : ContDiff ℝ ∞ (R₂ a.law a.mass) := by
  unfold R₂
  exact contDiff_const.mul (a.smooth_moment 2)

theorem A_pos : 0 < A a.law := by
  rw [A_eq]
  exact div_pos (a.positive (by fun_prop) (fun _ => sq_nonneg _) (fun _ h => by positivity))
    (by norm_num)

theorem positive_moment (l : ℝ) (n : ℕ) :
    0 < radiusMoment a.law (reciprocal a.mass l) n := by
  have m := a.mass_pos
  unfold radiusMoment
  apply a.positive ((reciprocal_radial a.radial m l).continuous.mul (by fun_prop))
  · intro u
    change 0 ≤ reciprocal a.mass l u * ‖u‖^n
    unfold reciprocal Collision.H
    positivity
  intro u h
  apply mul_pos _ (pow_pos (norm_pos_iff.mpr h) n)
  unfold reciprocal Collision.H
  positivity

theorem R_pos (l : ℝ) : 0 < R a.law a.mass l :=
  div_pos (a.positive_moment l 2) (by norm_num)

theorem R₂_pos (l : ℝ) : 0 < R₂ a.law a.mass l :=
  mul_pos (by norm_num) (a.positive_moment l 4)

theorem cold : R a.law a.mass 0 = A a.law / a.mass := by
  rw [R_eq,A_eq]
  simp only [Collision.H,zero_smul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero,Real.sqrt_sq a.mass_pos.le,integral_div]
  ring

end Seed

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
