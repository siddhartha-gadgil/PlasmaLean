/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularAnnulus

/-! # The regularized generator on phase representatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {e R A B : ℝ} {D H I : Space → Space}

variable {α : Fin 6 → ℝ} {γ : ℝ} {ν₀ : Fin 6 → ℝ → ℝ}


theorem jump_meas (h : ∀ i, Measurable (ν₀ i)) (γ : ℝ) (m : Measurable F) :
    Measurable (jump ν₀ γ F) :=
  (((Finset.measurable_fun_sum Finset.univ fun j =>
    fun _ => m.comp ((multi h γ).mp j).measurable).div_const 6).sub m).div_const γ

theorem jump_linear (ν₀ : Fin 6 → ℝ → ℝ) (γ : ℝ) (F G : Phase → ℝ) (t : ℝ) :
    jump ν₀ γ (F+t • G) = jump ν₀ γ F + t • jump ν₀ γ G := by
  ext z
  simp only [jump,Bath.AngleTest.operator,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem jump_zero (ν₀ : Fin 6 → ℝ → ℝ) (γ : ℝ) {z : Phase}
    (w : ∀ p, ‖p‖ = ‖z.2.2‖ → F (z.1,z.2.1,p) = 0) : jump ν₀ γ F z = 0 := by
  have v (θ : ℝ) (k : Turn) : F (z.1,z.2.1,Bath.turn θ k z.2.2) = 0 :=
    w _ ((turnLinear θ k).norm_map _)
  simp only [jump,Bath.AngleTest.operator,v,w _ rfl,Finset.sum_const_zero,
    zero_div,sub_zero]

theorem jump_outside (ν₀ : Fin 6 → ℝ → ℝ) (γ : ℝ)
    (off : ∀ z ∉ cylinder A R, F z = 0) {z : Phase} (d : z ∉ cylinder A R) :
    jump ν₀ γ F z = 0 := by
  apply jump_zero
  intro p h
  exact off _ (fun e => d ⟨e.1,mem_univ _,
    mem_closedBall_zero_iff.mpr (h.ge.trans (mem_closedBall_zero_iff.mp e.2.2))⟩)

theorem Smooth.jump_estimate (a : Smooth F) (p : ∀ i, 0 ≤ α i) (A R : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ γ > (0:ℝ), ∀ z ∈ cylinder A R,
      |jump (fun i r => α i/r^3) γ F z| ≤ C * (α z.2.1/‖z.2.2‖^3) * ‖z.2.2‖ := by
  let Y : Space → Average.Spacetime := fun x => WithLp.toLp 2 (0,x)
  have c : Continuous Y := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous.comp
    (continuous_const.prodMk continuous_id)
  let φ : Weight := fun i z => slot F i z.2
  have h (i : Fin 6) : ContDiff ℝ 2 (φ i) := (a.contDiff i).comp contDiff_snd
  choose C d k using fun i => Sample.param_op (Sample.slice_smooth h i)
    ((isCompact_closedBall (0:Space) A).image c) R
  refine ⟨‖C‖,norm_nonneg _,?_⟩
  intro γ g z e
  have n := cubic_nonneg p z.2.1 _ (norm_nonneg z.2.2)
  refine (k z.2.1 (Y z.1) ⟨_,e.1,rfl⟩ z.2.2 (mem_closedBall_zero_iff.mp e.2.2)
    _ _ n g).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (norm_le_pi_norm C z.2.1)) n) (norm_nonneg _)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
