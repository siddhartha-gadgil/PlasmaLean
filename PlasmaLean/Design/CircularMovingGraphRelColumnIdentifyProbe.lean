/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCompact
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Transported compact current tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column
open Planar.Line
open Metric


theorem ray_probe (σ : ℝ) {t : ℝ} (pt : 0 ≤ t) {φ : ℝ → ℝ}
    (c : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      ∀ s ∈ Ioc 0 t, ∀ x, ψ (s,x+σ*s) = φ (x+σ*t) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨t+1,t+2,by positivity,by linarith⟩
  let ψ := fun z : ℝ × ℝ => χ z.1 * φ (z.2+σ*(t-z.1))
  refine ⟨ψ,(χ.contDiff.comp contDiff_fst).mul (c.comp (by fun_prop : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.2+σ*(t-z.1)))),?_,?_⟩
  · let g := fun z : ℝ × ℝ => (z.1,z.2-σ*(t-z.1))
    refine HasCompactSupport.intro ((χ.hasCompactSupport.prod k).image
      (by unfold g; fun_prop : Continuous g)) ?_
    intro z hz
    by_cases h : z.1 ∈ tsupport χ
    · have n : z.2+σ*(t-z.1) ∉ tsupport φ :=
        fun e => hz ⟨(z.1,z.2+σ*(t-z.1)),⟨h,e⟩,by simp [g]⟩
      simp [ψ,image_eq_zero_of_notMem_tsupport n]
    simp [ψ,image_eq_zero_of_notMem_tsupport h]
  intro s hs x
  have w : s ∈ Metric.closedBall 0 χ.rIn := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos hs.1]
    exact hs.2.trans (lt_add_one t).le
  simp [ψ,χ.one_of_mem_closedBall w,show x+σ*s+σ*(t-s) = x+σ*t by ring]

theorem probe_formula (σ t : ℝ) (φ : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ)
    (e : ∀ s ∈ Ioc (0:ℝ) t, ∀ x : ℝ, ψ (s,x+σ*s) = φ (x+σ*t))
    {g : ℝ × ℝ → ℝ} (b : Integrable (fun z => ψ z * g z) (Planar.slab t)) :
    (∫ z, ψ z * g z ∂Planar.slab t) = -(∫ x, φ x * driven σ g (t,x)) := by
  rw [by_rays b σ,← integral_add_right_eq_self (fun x => φ x * driven σ g (t,x)) (σ*t),
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [driven,mul_neg,neg_neg,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [e s hs,show x+σ*t-σ*(t-s) = x+σ*s by ring]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
