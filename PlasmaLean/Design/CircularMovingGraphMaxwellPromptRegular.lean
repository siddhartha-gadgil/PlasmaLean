/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSplit

/-! # The regular volume contribution cancels to first order -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

variable {B : Space → Space} {A : ℝ → Space → Space} {F G : Map3}
  {J N : Ray → Map3} {M : ℝ}

theorem bulk_control (a : Tests A) (p : 0 ≤ M) (b : RegularBound B M) :
    ∃ f : Space → ℝ, Integrable f ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) 1, ∀ θ,
      ∀ᵐ x, ‖bulk B A t s θ x‖ ≤ f x := by
  obtain ⟨R,C,pc,e⟩ := a.control
  let S := ball (0:Space) (R+1)
  refine ⟨S.indicator (fun _ => M*C),
    (integrableOn_const (measure_ball_lt_top (x:=(0:Space)) (r:=R+1)).ne).integrable_indicator
      measurableSet_ball,fun t ht s hs θ => ?_⟩
  filter_upwards [b] with x h
  by_cases v : x ∈ S
  · rw [indicator_of_mem v]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul
      (((fderiv ℝ B x).le_opNorm _).trans ?_) (e t ht _).1 (norm_nonneg _) p)
    rw [show ‖(θ:Space)‖ = 1 by simp,mul_one]
    exact h.2
  have q : R ≤ ‖x - (s*t) • (θ:Space)‖ := by
    have g := norm_le_norm_sub_add x ((s*t) • (θ:Space))
    rw [norm_smul,show ‖(θ:Space)‖ = 1 by simp,mul_one,Real.norm_of_nonneg
      (mul_nonneg hs.1.le ht.1.le)] at g
    have w : R+1 ≤ ‖x‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr v)
    linarith [(mul_le_of_le_one_left ht.1.le hs.2).trans ht.2]
  simp [bulk,indicator_of_notMem v,(e t ht _).2 q]

theorem bulk_limit (a : Tests A) (m : MemLp B 2 volume) (g : Gradients B F G J N)
    (p : 0 ≤ M) (b : RegularBound B M) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (θ : Ray) :
    Tendsto (fun t => (∫ x, bulk B A t s θ x) + (∫ x, bulk B A t s (-θ) x))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨f,i,h⟩ := bulk_control a p b
  have j (t : ℝ) (pt : 0 < t) (w : Ray) := (split a m g pt s w).1
  have y : Tendsto (fun t => ∫ x, bulk B A t s θ x + bulk B A t s (-θ) x)
      (𝓝[>] 0) (𝓝 (∫ _ : Space, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ (i.add i)
    · filter_upwards [a.regular] with x hx
      have q := (tendsto_const_nhds (x:=fderiv ℝ B x (θ:Space))).inner (𝕜:=ℝ) (hx (s • (θ:Space)))
      simp only [bulk,coe_neg_sphere,map_neg,inner_neg_left,smul_neg,
        sub_neg_eq_add,← sub_eq_add_neg]
      simpa only [inner_sub_right,inner_zero_right,smul_smul,mul_comm s] using q
    · filter_upwards [short_time] with t ht
      exact ((j t ht.1 θ).add (j t ht.1 (-θ))).aestronglyMeasurable
    filter_upwards [short_time] with t ht
    filter_upwards [h t ht s hs θ,h t ht s hs (-θ)] with x e₁ e₂
    exact (norm_add_le _ _).trans (add_le_add e₁ e₂)
  rw [integral_zero] at y
  refine y.congr' ?_
  filter_upwards [short_time] with t ht
  exact integral_add (j t ht.1 _) (j t ht.1 _)

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
