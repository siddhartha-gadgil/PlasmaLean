/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterPartial

/-! # A uniform bound for the inverse chart and its logarithmic derivative -/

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

/-- Bound the value and its first derivative by one scalar function. -/
def firstSize (W : Space × Space → ℝ) (z : Space × Space) :=
  ‖W z‖ + ‖fderiv ℝ W z‖

/-- A closed incident window also contains the support of this majorant. -/
theorem firstSize_support {W : Space × Space → ℝ} (h : Function.support W ⊆ incomingBox) :
    Function.support (firstSize W) ⊆ incomingBox := by
  have k := (support_fderiv_subset ℝ (f := W)).trans
    (closure_minimal h box_compact.isClosed)
  intro x hx
  by_contra p
  have u : W x = 0 := Classical.byContradiction fun r => p (h r)
  have v : fderiv ℝ W x = 0 := Classical.byContradiction fun r => p (k r)
  exact hx (by simp [firstSize,u,v])

/-- Continuity of the majorant. -/
theorem firstSize_continuous {W : Space × Space → ℝ} (r : ContDiff ℝ 1 W) :
    Continuous (firstSize W) :=
  r.continuous.norm.add (r.continuous_fderiv (by simp)).norm

open Collision

namespace ProductChart

variable {out : Space × Space → Direction → Space} (a : ProductChart out)

/-- Product momentum cap over the entire incident box and unit sphere. -/
def outputBox : Set Space :=
  (Prod.fst ∘ Function.uncurry a.forward) '' (Direction ×ˢ incomingBox)

/-- This cap is independent of the incident weight and all its derivatives. -/
theorem outputBox_compact : IsCompact a.outputBox :=
  ((isCompact_sphere 0 1).prod box_compact).image a.smooth_forward.continuous.fst

/-- Inverse coordinates in the ordering needed for the compact parameter integral. -/
def pull (y : Space) (u : Space × Space) := a.backward u.2 (y,u.1)

/-- Jacobian in the same ordering. -/
def factor (y : Space) (u : Space × Space) := a.jac u.2 (y,u.1)

/-- A linear permutation of the joint variables preserves smoothness. -/
theorem permute {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Space → Space × Space → Y} (s : ContDiff ℝ ∞ (Function.uncurry G)) :
    ContDiff ℝ 1 (Function.uncurry
      (fun y : Space => fun u : Space × Space => G u.2 (y,u.1))) :=
  (s.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    (contDiff_snd.snd.prodMk (contDiff_fst.prodMk contDiff_snd.fst))

/-- The inverse coordinates are jointly continuously differentiable. -/
theorem pull_c1 : ContDiff ℝ 1 (Function.uncurry a.pull) := permute a.smooth_backward

/-- The same holds for the absolute determinant since it never vanishes. -/
theorem factor_c1 : ContDiff ℝ 1 (Function.uncurry a.factor) := permute a.smooth_jac

/-- The absolute determinant is everywhere positive. -/
theorem factor_pos (y : Space) (u : Space × Space) : 0 < a.factor y u :=
  a.jac_pos u.2 (y,u.1)

/-- The incidence condition puts the output in the fixed box. -/
theorem output_mem {y : Space} {u : Space × Space}
    (t : u.2 ∈ Direction) (h : a.pull y u ∈ incomingBox) : y ∈ a.outputBox :=
  ⟨(u.2,a.pull y u),⟨t,h⟩,congrArg Prod.fst (a.forward_backward u.2 (y,u.1))⟩

/-- Even for signed, merely measurable weights the representative has
pointwise support in the output cap. -/
theorem marginal_support {W : Space × Space → ℝ} (h : Function.support W ⊆ incomingBox) :
    Function.support (a.marginal W) ⊆ a.outputBox := by
  intro y hy
  by_contra p
  apply hy
  refine integral_eq_zero_of_ae (ae_of_all _ fun l => ?_)
  refine integral_eq_zero_of_ae (ae_of_all _ fun d => ?_)
  have e : W (a.backward d (y,l)) = 0 := by
    by_contra nz
    exact p (a.output_mem (u := (l,d)) d.property (h nz))
  simp [full,lift,e]

/-- Bound the inverse derivative and the relative derivative of the
Jacobian on the whole relevant compact set. -/
theorem derivative_constants :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ a.outputBox, ∀ u ∈ samples,
      ‖sampleDerivative a.pull y u‖ ≤ C ∧
      ‖sampleDerivative a.factor y u‖ ≤ C * a.factor y u := by
  have p := sampleDerivative_continuous a.pull_c1
  have t := sampleDerivative_continuous a.factor_c1
  have v := t.norm.div a.factor_c1.continuous (fun z => (a.factor_pos z.1 z.2).ne')
  obtain ⟨C,b⟩ := (a.outputBox_compact.prod samples_compact).exists_bound_of_continuousOn
    (p.norm.add v).continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro y hy u hu
  have m : ‖sampleDerivative a.pull y u‖ +
      ‖sampleDerivative a.factor y u‖ / a.factor y u ≤ max C 0 :=
    (le_abs_self _).trans ((b (y,u) ⟨hy,hu⟩).trans (le_max_left _ _))
  exact ⟨le_trans (le_add_of_nonneg_right
    (div_nonneg (norm_nonneg _) (a.factor_pos y u).le)) m,
    (div_le_iff₀ (a.factor_pos y u)).mp ((le_add_of_nonneg_left (norm_nonneg _)).trans m)⟩

end ProductChart

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
