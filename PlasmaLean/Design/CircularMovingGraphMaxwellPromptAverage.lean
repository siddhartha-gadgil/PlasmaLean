/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptFace

/-! # Spherical average of the jump coefficient -/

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

open Real
namespace Face

theorem average (b : Face) :
    Integrable b.loss sphereLaw ∧ (∫ θ, b.loss θ ∂sphereLaw) = 2 * π * b.area := by
  let f := fun θ : Ray => fun q => faceJac b.F q *
    (|⟪b.n q,(θ:Space)⟫| * ‖b.J q‖ ^ 2)
  have a : Continuous (Function.uncurry f) := by
    exact (b.jac.comp continuous_snd).mul
      (((b.cn.comp continuous_snd).inner (𝕜:=ℝ) (continuous_subtypeVal.comp
        continuous_fst)).abs.mul ((b.cj.comp continuous_snd).norm.pow 2))
  have i : Integrable (Function.uncurry f) (sphereLaw.prod cellMeasure) := by
    obtain ⟨D,p,h⟩ := cap (b.jac.smul b.cj)
    obtain ⟨M,_,m⟩ := cap b.cj
    refine (integrable_const (D*M)).mono' a.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h,Measure.quasiMeasurePreserving_snd.ae m]
      with x hx mx
    change ‖faceJac b.F x.2 • b.J x.2‖ ≤ D at hx
    rw [norm_smul] at hx
    simp only [Function.uncurry,f,norm_mul,Real.norm_eq_abs,abs_abs,
      abs_of_nonneg (sq_nonneg ‖b.J x.2‖)]
    rw [real_inner_comm]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (b.pair_cap x.1 x.2)) (abs_nonneg _)).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul hx mx (norm_nonneg _) p
  refine ⟨i.integral_prod_left,?_⟩
  change (∫ θ : Ray, (∫ q, f θ q ∂cellMeasure) ∂sphereLaw) = _
  rw [integral_integral_swap i,area,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  dsimp only [f]
  rw [integral_const_mul,integral_mul_const,speed (b.unit q)]
  ring

end Face

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
