/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteMatch

/-! # Uniform truncation of wall-zero virtual velocities -/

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

variable {D W : Set Space} {V Y Z : Space → Space} {R : ℝ}


/-- Truncate in the target, where derivative loss cancels the amplitude
scaling. No regularity of the wall and no vanishing derivative on it are used. -/
theorem target_cut :
    ∃ B : Space × ℝ → Space, ContDiff ℝ 1 B ∧
      (∀ x, ‖x‖ < 1 → B x = x.1) ∧ (∀ x, 2 < ‖x‖ → B x = 0) ∧
      ∃ C : ℝ, ∀ x, ‖fderiv ℝ B x‖ ≤ C := by
  obtain ⟨φ,c,_,h,e⟩ := exists_contDiff_support_eq_eq_one_iff (n:=1)
    (isOpen_ball (x:=(0:Space × ℝ)) (ε:=2))
    isClosed_closedBall (closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
  let B := φ • (@Prod.fst Space ℝ)
  have b : ContDiff ℝ 1 B := c.smul contDiff_fst
  have j : HasCompactSupport φ := by
    rw [HasCompactSupport,tsupport,h]
    exact isCompact_of_isClosed_isBounded isClosed_closure isBounded_ball.closure
  have k : HasCompactSupport B := j.smul_right
  refine ⟨B,b,fun x hx => ?_,fun x hx => ?_,
    (k.fderiv ℝ).exists_bound_of_continuous (b.continuous_fderiv one_ne_zero)⟩
  · simp [B,(e x).mp (by simpa using hx.le)]
  have f : φ x = 0 := by
    by_contra n
    have v : x ∈ Function.support φ := n
    rw [h,mem_ball,dist_zero_right] at v
    exact not_lt_of_ge hx.le v
  simp [B,f]

def truncateWall (V : Space → Space) (B : Space × ℝ → Space)
    (F : Space → Space × ℝ) (n : ℕ) :=
  V - ((n:ℝ)+1)⁻¹ • (B ∘ (((n:ℝ)+1) • F))

theorem truncate_bound {F : Space → Space × ℝ} {B : Space × ℝ → Space}
    (v : ContDiff ℝ 1 V) (f : ContDiff ℝ 1 F) (b : ContDiff ℝ 1 B)
    (k : IsCompact (closure W)) (a : ∀ x, ‖fderiv ℝ B x‖ ≤ R) :
    ∃ C : ℝ, ∀ n x, x ∈ W → ‖fderiv ℝ (truncateWall V B F n) x‖ ≤ C := by
  obtain ⟨C,c⟩ := k.exists_bound_of_continuousOn (v.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M,m⟩ := k.exists_bound_of_continuousOn (f.continuous_fderiv one_ne_zero).continuousOn
  have p := (norm_nonneg _).trans (a 0)
  refine ⟨C+R*M,fun n x hx => ?_⟩
  let r : ℝ := (n:ℝ)+1
  have pr : 0 < r := by unfold r; positivity
  have d := f.differentiable one_ne_zero x
  have t : DifferentiableAt ℝ (r • F) x := d.const_smul r
  have l := b.differentiable one_ne_zero (r • F x)
  have i : DifferentiableAt ℝ (B ∘ (r • F)) x := l.comp x t
  unfold truncateWall
  rw [fderiv_sub (v.differentiable one_ne_zero x) (i.const_smul r⁻¹),fderiv_const_smul i,
    fderiv_comp x l t,fderiv_const_smul d]
  apply (norm_sub_le _ _).trans
  refine add_le_add (c _ (subset_closure hx)) ?_
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr),Real.norm_eq_abs,abs_of_pos pr]
  have z := mul_le_mul (a (r • F x)) (m _ (subset_closure hx)) (norm_nonneg _) p
  convert z using 1
  field_simp
  exact mul_comm _ _

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
