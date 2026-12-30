/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayRelative

/-! # A relative stress estimate for one unbalanced patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {ψ θ : Space → ℝ} {f : Space → Space} {W K : Set Space} {C M N r : ℝ}

theorem total_estimates (a : Anchor ψ) (h : Load f) (c : IsCompact K)
    (s : tsupport f ⊆ K) (k : KernelBound ψ K C)
    (g : Along ψ θ f r M) (n : ∀ z, 0 ≤ θ z) {v : Space} (hv : ‖v‖ ≤ 1) (z : Space) :
    ‖moveStress a h z v‖ ≤
      16*C*θ z * (∫ y in K, ‖f y‖) + volume.real (tsupport ψ) * (16*C * (M*r*θ z)) ∧
    ‖fderiv ℝ (fun x => moveStress a h x v) z‖ ≤
      16*C*θ z * (∫ y in K, ‖f y‖) + volume.real (tsupport ψ) * (16*C * (M + M*r*θ z)) := by
  have d := h.tensor_local a v
  have l := a.compact.isCompact
  have e : (fun x => moveStress a h x v) = fun x =>
      average K (tensor ψ f v) x + average (tsupport ψ) (Function.swap (tensor ψ f v)) x :=
    two_averages d c l (fun _ _ hy => vanish_tensor _ _ _ fun m => hy (s m.2))
      (fun _ _ hb => vanish_tensor _ _ _ fun m => hb m.1)
  obtain ⟨u,w⟩ := front_average a h c k g n hv z
  obtain ⟨i,j⟩ := back_average a h s k g hv z
  constructor
  · rw [congrFun e z]
    exact (norm_add_le _ _).trans (add_le_add u i)
  · rw [e,fderiv_fun_add (d.average_derivative c z).2.differentiableAt
      (d.flip.average_derivative l z).2.differentiableAt]
    exact (norm_add_le _ _).trans (add_le_add w j)

def cost (ψ : Space → ℝ) (C M N : ℝ) :=
  16*C*N + volume.real (tsupport ψ) * (32*C*M)

theorem cost_nonneg (ψ : Space → ℝ) (u : 0 ≤ C) (m : 0 ≤ M) (n : 0 ≤ N) :
    0 ≤ cost ψ C M N := by unfold cost; positivity

theorem move_relative (a : Anchor ψ) (h : Load f) (c : IsCompact K)
    (s : tsupport f ⊆ K) (k : KernelBound ψ K C) (g : Along ψ θ f r M)
    (m : 0 ≤ M) (u : 0 ≤ N) (t : ∀ z, θ z ∈ Icc (0:ℝ) 1) (p : r ∈ Icc (0:ℝ) 1)
    (l : (∫ y in K, ‖f y‖) ≤ N*r) (w : region (tsupport ψ) (tsupport f) ⊆ W) :
    Relative W θ r (cost ψ C M N) (fun y => f y - deposit ψ f y) := by
  refine ⟨moveStress a h,move_solves a h,(fun z hz => move_off a h (fun v => hz (w v))),?_⟩
  intro z v hv
  obtain ⟨A,B⟩ := total_estimates a h c s k g (fun z => (t z).1) hv z
  have nc := k.nonneg
  obtain ⟨tz,zl⟩ := t z
  obtain ⟨pr,lr⟩ := p
  have j : 16*C*θ z * (∫ y in K, ‖f y‖) ≤ 16*C*N*r*θ z :=
    (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 16*C*θ z)).trans (le_of_eq (by ring))
  have small := (mul_le_of_le_one_left tz lr).trans zl
  constructor
  · refine A.trans ((add_le_add_left j _).trans ?_)
    unfold cost
    rw [add_mul,add_mul]
    exact add_le_add le_rfl (by
      have q : 0 ≤ volume.real (tsupport ψ) * (16*C*M) * r * θ z := by positivity
      linarith)
  · have d : 16*C*N*r*θ z ≤ 16*C*N := by
      rw [mul_assoc _ r]
      exact mul_le_of_le_one_right (by positivity) small
    refine B.trans (add_le_add (j.trans d) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have e : M*r*θ z ≤ M := by rw [mul_assoc]; exact mul_le_of_le_one_right m small
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl e)
      (by positivity : 0 ≤ 16*C)).trans (le_of_eq (by ring))

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
