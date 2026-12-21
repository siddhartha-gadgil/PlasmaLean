/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularArcBounds
public import Mathlib.Analysis.ODE.Gronwall

/-! # Clamped solutions of a shifted transverse equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology

open Metric TubeFlow

theorem small_family {F : ℝ → Plane → Plane} {T r K : ℝ}
    (pt : 0 ≤ T) (pr : 0 < r) (pk : 0 ≤ K)
    (hc : ∀ x ∈ closedBall (0:Plane) r, ContinuousOn (fun t => F t x) (Icc (-T) T))
    (lip : ∀ t ∈ Icc (-T) T, ∀ u ∈ closedBall (0:Plane) r, ∀ v ∈ closedBall (0:Plane) r,
      ‖F t u - F t v‖ ≤ K * ‖u-v‖)
    (bd : ∀ t ∈ Icc (-T) T, ‖F t 0‖ ≤ 1) :
    ∃ X : Plane → ℝ → Plane, ∀ z ∈ closedBall (0:Plane) 1, X z 0 = z ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt (X z) (F t (TubeFlow.clamp r (X z t))) t := by
  have le : -T ≤ T := by linarith
  let τ := projIcc (-T) T le
  let g (t : ℝ) (x : Plane) := F (τ t) (TubeFlow.clamp r x)
  let J := Icc (-T-1) (T+1)
  let k : NNReal := ⟨K,pk⟩
  have hg (t : ℝ) : LipschitzWith (k * 2) (g t) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    rw [NNReal.coe_mul, mul_assoc]
    exact (lip _ (τ t).property _ (clamp_mem pr x) _ (clamp_mem pr y)).trans
      (mul_le_mul_of_nonneg_left ((clamp_lip pr).norm_sub_le x y) pk)
  let L : NNReal := ⟨K * r + 1, by positivity⟩
  let a : NNReal := ⟨L * (T+1) + 1, by positivity⟩
  have hmid : (0:ℝ) ∈ Ioo (-T-1) (T+1) := ⟨by linarith, by linarith⟩
  let t₀ : J := ⟨0,Ioo_subset_Icc_self hmid⟩
  have hp : IsPicardLindelof g t₀ (0:Plane) a 1 L (k*2) := by
    refine ⟨fun t _ => (hg t).lipschitzOnWith, ?_, ?_, ?_⟩
    · intro x _
      exact ((hc _ (clamp_mem pr x)).domRestrict.comp
        (show Continuous τ from continuous_projIcc)).continuousOn
    · intro t _ x _
      have b := lip _ (τ t).property _ (clamp_mem pr x) _ (mem_closedBall_self pr.le)
      rw [sub_zero] at b
      exact (norm_le_norm_sub_add _ (F (τ t) 0)).trans
        (add_le_add (b.trans (mul_le_mul_of_nonneg_left
          (by simpa using clamp_mem pr x : ‖TubeFlow.clamp r x‖ ≤ r) pk)) (bd _ (τ t).property))
    · simp [a, t₀]
      rw [add_comm (1:ℝ) T, max_self]
      change (L:ℝ) * (T+1) ≤ (L:ℝ) * (T+1) + 1 - 1
      linarith
  obtain ⟨X,hX,C,_⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨X,fun z hz => ⟨(hX z hz).1,?_⟩⟩
  intro t ht
  have h : t ∈ Ioo (-T-1) (T+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have d := ((hX z hz).2 t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)
  simpa only [g,τ,projIcc_of_mem le ht] using d

end PlasmaLean.Circular.Construction.Flow.Persist
