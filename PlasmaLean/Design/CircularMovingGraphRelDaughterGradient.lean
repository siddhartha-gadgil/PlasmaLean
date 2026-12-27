/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterConstants

/-! # Integrated derivative bounds for signed compact product marginals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

open Collision

namespace ProductChart

variable {out : Space × Space → Direction → Space} (a : ProductChart out)

variable {W : Space × Space → ℝ} {C : ℝ}

/-- Differentiability in the first variable with the second held fixed. -/
theorem partial_diff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Space → Space × Space → Y} (s : ContDiff ℝ 1 (Function.uncurry F))
    (u : Space × Space) : Differentiable ℝ (fun z => F z u) :=
  (s.comp (contDiff_id.prodMk (contDiff_const (c := u)))).differentiable (by simp)

/-- The integrand is C¹ jointly in the output and both integration variables. -/
theorem sample_c1 (r : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (Function.uncurry (a.sample W)) :=
  a.factor_c1.mul (r.comp a.pull_c1)

/-- Bound the derivative of the signed integrand by the positive integrand
carrying the first derivative majorant. Retaining the Jacobian allows one to
change variables back without loss of a volume factor. -/
theorem sample_gradient (r : ContDiff ℝ 1 W) (h : Function.support W ⊆ incomingBox)
    (b : ∀ y ∈ a.outputBox, ∀ u ∈ samples,
      ‖sampleDerivative a.pull y u‖ ≤ C ∧
      ‖sampleDerivative a.factor y u‖ ≤ C * a.factor y u)
    (y : Space) {u : Space × Space} (t : u ∈ samples) :
    ‖sampleDerivative (a.sample W) y u‖ ≤ C * a.sample (firstSize W) y u := by
  let J := fun z => a.factor z u
  let F := fun z => a.pull z u
  have d : Differentiable ℝ J := partial_diff a.factor_c1 u
  have p : Differentiable ℝ F := partial_diff a.pull_c1 u
  have k := r.differentiable (by simp)
  have s := gradient_mul d (k.comp p) y
  have l := gradient_comp k p y
  have j : 0 < J y := a.factor_pos y u
  change ‖fderiv ℝ (fun x => J x * (W ∘ F) x) y‖ ≤ C * (J y * firstSize W (F y))
  refine s.trans ?_
  rw [Real.norm_of_nonneg j.le,Function.comp_apply]
  refine (add_le_add (mul_le_mul_of_nonneg_left l j.le) le_rfl).trans ?_
  by_cases a₀ : F y ∈ incomingBox
  · have ⟨b₁,b₂⟩ := b y (a.output_mem t.2 a₀) u t
    calc
      _ ≤ J y * (‖fderiv ℝ W (F y)‖ * C) + ‖W (F y)‖ * (C * J y) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left b₁ (norm_nonneg _)) j.le)
          (mul_le_mul_of_nonneg_left b₂ (norm_nonneg _))
      _ = _ := by rw [firstSize]; ring
  · have g : W (F y) = 0 := Classical.byContradiction fun v => a₀ (h v)
    have k : fderiv ℝ W (F y) = 0 := Classical.byContradiction fun v =>
      a₀ (closure_minimal h box_compact.isClosed (support_fderiv_subset ℝ v))
    simp [firstSize,g,k]

/-- The pointwise derivative of the boosted laboratory gain is controlled
by the same gain operator on a nonnegative weight. -/
theorem marginal_gradient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Space × Space → ℝ, ContDiff ℝ 1 W →
      Function.support W ⊆ incomingBox → ∀ y,
        ‖fderiv ℝ (a.marginal W) y‖ ≤ C * a.marginal (firstSize W) y := by
  obtain ⟨C,p,b⟩ := a.derivative_constants
  refine ⟨C,p,?_⟩
  intro W r h y
  have e := funext (a.sample_eq r.continuous h)
  have j := firstSize_continuous r
  rw [e,a.sample_eq j (firstSize_support h),← integral_const_mul]
  exact derivative_average_bound (a.sample_c1 r) y
    (continuous_const.mul (a.sample_continuous j y)) (fun _ => a.sample_gradient r h b y)

/-- Total mass of a signed laboratory marginal equals the integral of its weight. -/
theorem marginal_integral (m : Measurable W) (i : Integrable W) :
    (∫ y, a.marginal W y) = ∫ x, W x := by
  have b := a.marginal_test m i (φ := fun _ => 1) measurable_const
    (C := 1) (fun _ => by simp)
  simp only [one_mul] at b
  rw [b,integral_fun_fst W,probReal_univ,one_smul]
  rfl

/-- An L¹ gradient estimate uniform in all compact, signed incident weights. -/
theorem integrated_gradient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Space × Space → ℝ, ContDiff ℝ 1 W →
      Function.support W ⊆ incomingBox →
      Integrable (fun y => ‖fderiv ℝ (a.marginal W) y‖) ∧
      (∫ y, ‖fderiv ℝ (a.marginal W) y‖) ≤ C * ∫ x, firstSize W x := by
  obtain ⟨C,p,b⟩ := a.marginal_gradient
  refine ⟨C,p,?_⟩
  intro W r h
  have t := firstSize_continuous r
  have u := t.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_support_subset_isCompact box_compact (firstSize_support h))
  have i := (a.marginal_integrable t.measurable u).const_mul C
  have v := a.smooth_family (n := 1) (W := fun _ : Space => W) (r.comp contDiff_snd)
    (fun _ => h) contDiff_id
  have d : ContDiff ℝ 1 (a.marginal W) := v
  refine ⟨(i.mono' (d.continuous_fderiv (by simp)).aestronglyMeasurable
    (ae_of_all _ (b W r h))).norm,?_⟩
  rw [← a.marginal_integral t.measurable u,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) i
    (ae_of_all _ (b W r h))

end ProductChart

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
