/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointSupport
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-! # Smoothing the driven field and adding strip errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel


/-- Indicator of the union of the two width-η front strips. -/
def strip (η : ℝ) (x : ℝ × ℝ) :=
  if |x.2 - x.1| ≤ η ∨ |x.2 + x.1| ≤ η then (1:ℝ) else 0

theorem strip_nonneg (η : ℝ) (x : ℝ × ℝ) : 0 ≤ strip η x := by
  unfold strip
  split <;> norm_num

theorem strip_le (η : ℝ) (x : ℝ × ℝ) : strip η x ≤ 1 := by
  unfold strip
  split <;> norm_num

/-- Smooth approximations with derivative loss confined to the two strips. -/
def FrontApprox (U : ℝ × ℝ → Space) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ F : ℝ × ℝ → Space, ContDiff ℝ ∞ F ∧
    ∀ x, ‖U x - F x‖ ≤ C * (η + strip η x) ∧
      ∀ v : ℝ, |v| ≤ 1 → ‖fderiv ℝ F x (1,v)‖ ≤ C * (1 + strip η x / η)

namespace FrontApprox
variable {U W : ℝ × ℝ → Space}

theorem add (a : FrontApprox U) (b : FrontApprox W) :
    FrontApprox (fun x => U x + W x) := by
  obtain ⟨C,c,h⟩ := a
  obtain ⟨D,d,j⟩ := b
  refine ⟨C+D,by positivity,fun η p => ?_⟩
  obtain ⟨F,f,u⟩ := h η p
  obtain ⟨G,g,w⟩ := j η p
  refine ⟨_,f.add g,fun x => ⟨?_,fun v hv => ?_⟩⟩
  · rw [show U x + W x - (F x + G x) = U x - F x + (W x - G x) by abel,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (u x).1 (w x).1)
  rw [fderiv_fun_add (f.differentiable (by simp) x) (g.differentiable (by simp) x),
    add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((u x).2 v hv) ((w x).2 v hv))

/-- Tau Ceti's normalized mollification retains the exact Lipschitz constant. -/
theorem driven {K : ℝ≥0} (a : LipschitzWith K U) : FrontApprox U := by
  refine ⟨K,K.coe_nonneg,fun η p => ?_⟩
  let ρ : ContDiffBump (0:ℝ × ℝ) := ⟨η/2,η,half_pos p,half_lt_self p⟩
  let F := ρ.normed Measure.addHaar ⋆[ContinuousLinearMap.lsmul ℝ ℝ, Measure.addHaar] U
  have f : ContDiff ℝ ∞ F := ρ.contDiff_normed_convolution a.continuous.locallyIntegrable
  have l : LipschitzWith K F := a.normed_convolution ρ
  refine ⟨F,f,fun x => ⟨?_,fun v hv => ?_⟩⟩
  · rw [← dist_eq_norm, dist_comm]
    exact (a.dist_normed_convolution_le ρ x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (strip_nonneg η x)) K.coe_nonneg)
  have t : ‖((1:ℝ),v)‖ ≤ 1 := by simpa [Prod.norm_def] using hv
  exact ((fderiv ℝ F x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ l) _).trans
    (mul_le_mul_of_nonneg_left (t.trans (le_add_of_nonneg_right
      (div_nonneg (strip_nonneg η x) p.le))) K.coe_nonneg)
end FrontApprox

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
