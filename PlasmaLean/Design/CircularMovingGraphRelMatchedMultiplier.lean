/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedBoundary

/-! # Smooth extension of products with a flat factor across vacuum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Edge

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Set E} {f : E → F} {g : E → G}

variable [FiniteDimensional ℝ E]

theorem Flat.diff (o : Region Ω) (a : Flat Ω f) (b : Moderate Ω g)
    (B : F →L[ℝ] G →L[ℝ] H) : Differentiable ℝ (fun x => B (f x) (g x)) := by
  intro x
  by_cases h : x ∈ Ω
  · exact (B.hasFDerivAt_of_bilinear (a.smooth.differentiable (by simp) x).hasFDerivAt
      (b.diff x h).hasFDerivAt).differentiableAt
  exact (a.contact o b.growth B h).differentiableAt

theorem Flat.product_derive (o : Region Ω) (a : Flat Ω f) (b : Moderate Ω g)
    (B : F →L[ℝ] G →L[ℝ] H) (v : E) :
    (fun x => fderiv ℝ (fun y => B (f y) (g y)) x v) =
      fun x => B (f x) (fderiv ℝ g x v) + B (fderiv ℝ f x v) (g x) := by
  funext x
  by_cases h : x ∈ Ω
  · rw [(B.hasFDerivAt_of_bilinear (a.smooth.differentiable (by simp) x).hasFDerivAt
      (b.diff x h).hasFDerivAt).fderiv]
    rfl
  rw [(a.contact o b.growth B h).fderiv,a.zero x h,(a.derivative o).zero x h]
  simp

/-- All derivatives extend without choosing values for the potentially
singular factor on the exterior. -/
theorem Flat.bilinear (o : Region Ω) (a : Flat Ω f) (b : Moderate Ω g)
    (B : F →L[ℝ] G →L[ℝ] H) : Flat Ω (fun x => B (f x) (g x)) := by
  refine ⟨contDiff_infty.mpr ?_,fun x hx => by simp [a.zero x hx]⟩
  intro n
  induction n generalizing f g with
  | zero => exact contDiff_zero.mpr (a.diff o b B).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨a.diff o b B,fun h => by simp at h,?_⟩
    intro v
    rw [a.product_derive o b B v]
    exact (ih a (b.derive v)).add (ih (a.derive o v) b)

theorem Flat.smul {k : E → ℝ} (o : Region Ω) (a : Flat Ω f) (b : Moderate Ω k) :
    Flat Ω (fun x => k x • f x) :=
  a.bilinear o b (ContinuousLinearMap.lsmul ℝ ℝ).flip

theorem Flat.mul {j k : E → ℝ} (o : Region Ω) (a : Flat Ω j) (b : Moderate Ω k) :
    Flat Ω (fun x => j x * k x) :=
  a.bilinear o b (ContinuousLinearMap.lsmul ℝ ℝ)

theorem Flat.apply {H : E → F →L[ℝ] G} (o : Region Ω)
    (a : Flat Ω H) (b : Moderate Ω f) :
    Flat Ω (fun x => H x (f x)) :=
  a.bilinear o b (ContinuousLinearMap.apply ℝ G).flip

theorem Flat.pair {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {j k : E → F} (o : Region Ω) (a : Flat Ω j) (b : Moderate Ω k) :
    Flat Ω (fun x => ⟪j x,k x⟫) :=
  a.bilinear o b (innerSL ℝ)

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
