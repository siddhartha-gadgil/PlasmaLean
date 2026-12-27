/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalLimit
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateInitial
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionTrace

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

def slab (T : ℝ) (X : Y → ℝ) (F : ℝ → Y → ℝ) (z : ℝ × Y) :=
  extend T (X z.2) (fun t => F t z.2) z.1

theorem slab_local (T : ℝ) (c : Measurable X) (m : Measurable (Function.uncurry F))
    {M N : ℝ} (x : ∀ y, ‖X y‖ ≤ M) (b : ∀ t y, ‖F t y‖ ≤ N) :
    LocallyIntegrable (slab T X F) volume := by
  have i : Measurable (slab T X F) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) (c.comp measurable_snd)
      (Measurable.ite (measurableSet_le measurable_fst measurable_const) m measurable_const)
  intro z
  refine ⟨closedBall z 1,closedBall_mem_nhds _ one_pos,
    IntegrableOn.of_bound measure_closedBall_lt_top i.aestronglyMeasurable (max M (max N 0)) ?_⟩
  filter_upwards with y
  unfold slab extend
  split_ifs
  · exact (x _).trans (le_max_left _ _)
  · exact (b _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  rw [norm_zero]
  exact (le_max_right _ _).trans (le_max_right _ _)

def tensor (κ : ℝ) (k : Y → ℝ) (z : ℝ × Y) := bump κ z.1 * k z.2

theorem tensor_compact (p : 0 < κ) (s : HasCompactSupport k) : HasCompactSupport (tensor κ k) := by
  apply HasCompactSupport.intro (IsCompact.prod (bump_compact (X:=ℝ) p).isCompact s.isCompact)
  intro y hy
  rcases not_and_or.mp hy with a|a
  · simp [tensor,image_eq_zero_of_notMem_tsupport a]
  simp [tensor,image_eq_zero_of_notMem_tsupport a]

abbrev productMap : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ

theorem product_eq (j : LocallyIntegrable (slab T X F) volume) (p : 0 < κ)
    (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k) (z : ℝ × Y) :
    (slab T X F ⋆[productMap,volume] tensor κ k) (z.1-κ,z.2) =
    smooth T (sweep X k z.2) (fun t => sweep (F t) k z.2) κ z.1 := by
  have m : ContDiff ℝ ∞ (tensor κ k) :=
    ((bump_smooth κ).comp contDiff_fst).mul (c.comp contDiff_snd)
  have o := tensor_compact p s
  have u : Integrable (fun y => slab T X F y * tensor κ k ((z.1-κ,z.2)-y)) :=
    o.convolutionExists_right productMap j m.continuous (z.1-κ,z.2)
  change (∫ y, slab T X F y * tensor κ k ((z.1-κ,z.2)-y)
    ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod _ u]
  unfold smooth
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [slab,tensor,sweep,atCenter,Prod.fst_sub,Prod.snd_sub,extend]
  split_ifs
  · rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    ring
  · rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    ring
  simp

theorem joint_smooth (j : LocallyIntegrable (slab T X F) volume) (p : 0 < κ)
    (c : ContDiff ℝ ∞ k) (s : HasCompactSupport k) :
    ContDiff ℝ ∞ (fun z : ℝ × Y => smooth T (sweep X k z.2)
      (fun t => sweep (F t) k z.2) κ z.1) := by
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have m : ContDiff ℝ ∞ (tensor κ k) :=
    ((bump_smooth κ).comp contDiff_fst).mul (c.comp contDiff_snd)
  have o := tensor_compact p s
  have h : ContDiff ℝ ∞ (fun z : ℝ × Y =>
      (slab T X F ⋆[A,volume] tensor κ k) (z.1-κ,z.2)) :=
    (o.contDiff_convolution_right A j m).comp (by fun_prop :
      ContDiff ℝ ∞ (fun z : ℝ × Y => (z.1-κ,z.2)))
  exact Eq.mp (congrArg (ContDiff ℝ ∞) (funext (product_eq j p c s))) h

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
