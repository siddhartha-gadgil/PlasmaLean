/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalJoint

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

local instance : (volume : Measure (ℝ × Y)).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Y)).IsAddHaarMeasure
  infer_instance

variable {T κ : ℝ} {F : ℝ → Y → ℝ} {X k : Y → ℝ}


theorem spatial_deriv (j : LocallyIntegrable (slab T X F) volume) (p : 0 < κ)
    (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k) (t : ℝ) (x v : Y) :
    let G := fun y => fderiv ℝ k y v
    fderiv ℝ (fun y => smooth T (sweep X k y) (fun u => sweep (F u) k y) κ t) x v =
    smooth T (sweep X G x) (fun u => sweep (F u) G x) κ t := by
  intro G
  have cg : ContDiff ℝ ∞ G := (c.fderiv_right (by simp)).clm_apply contDiff_const
  have sg : HasCompactSupport G := by
    refine HasCompactSupport.intro (s.fderiv ℝ).isCompact ?_
    intro y hy
    simp [G,image_eq_zero_of_notMem_tsupport hy]
  have m : ContDiff ℝ ∞ (tensor κ k) :=
    ((bump_smooth κ).comp contDiff_fst).mul (c.comp contDiff_snd)
  have o := tensor_compact p s
  have e : (fun y => smooth T (sweep X k y) (fun u => sweep (F u) k y) κ t) =
      (slab T X F ⋆[productMap,volume] tensor κ k) ∘ (fun y => (t-κ,y)) :=
    funext fun y => (product_eq j p c s (t,y)).symm
  have b := o.hasFDerivAt_convolution_right productMap j (m.of_le (by simp)) (t-κ,x)
  have l := b.comp x ((hasFDerivAt_const (t-κ) x (𝕜:=ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) x))
  rw [e,l.fderiv,← product_eq j p cg sg (t,x)]
  change (slab T X F ⋆[productMap.precompR (ℝ × Y),volume] fderiv ℝ (tensor κ k)) (t-κ,x) (0,v) = _
  rw [convolution_precompR_apply productMap j (o.fderiv ℝ) (m.continuous_fderiv (by simp))]
  apply integral_congr_ae
  filter_upwards with y
  let z := (t-κ,x)-y
  have d := (((bump_smooth κ).differentiable (by simp) _).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ ℝ Y).hasFDerivAt).mul
    (((c.differentiable (by simp) _).hasFDerivAt).comp z
      (ContinuousLinearMap.snd ℝ ℝ Y).hasFDerivAt)
  change slab T X F y * fderiv ℝ (tensor κ k) z (0,v) = slab T X F y * tensor κ G z
  unfold tensor
  erw [d.fderiv]
  simp [G]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
