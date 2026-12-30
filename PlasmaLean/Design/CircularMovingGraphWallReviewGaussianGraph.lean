/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianClassical

/-! # The first Sobolev norm as the closed graph of the spatial gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

abbrev Pair := Lp ℝ 2 (volume : Measure Space) × Lp Space 2 (volume : Measure Space)

def size (U : Pair) := ‖U.1‖^2 + ‖U.2‖^2

theorem size_cont : Continuous size := by unfold size; fun_prop

theorem pair_bound (U : Pair) : ‖U‖^2 ≤ size U := by
  rw [Prod.norm_def,size]
  rcases le_total ‖U.1‖ ‖U.2‖ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (sq_nonneg _)

structure Test (f : Space → ℝ) : Prop where
  regular : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {f g : Space → ℝ}

theorem Test.gradient (h : Test f) :
    Continuous (_root_.gradient f) ∧ HasCompactSupport (_root_.gradient f) := by
  refine ⟨(InnerProductSpace.toDual ℝ Space).symm.continuous.comp
    (h.regular.continuous_fderiv (by simp)),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact h.compact.isCompact
  intro x hx
  by_contra z
  have a : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp z
  exact hx (by simp [_root_.gradient,a.fderiv_eq])

theorem Test.val_mem (h : Test f) : MemLp f 2 volume :=
  h.regular.continuous.memLp_of_hasCompactSupport h.compact

theorem Test.der_mem (h : Test f) : MemLp (_root_.gradient f) 2 volume :=
  h.gradient.1.memLp_of_hasCompactSupport h.gradient.2

def Test.jet (h : Test f) : Pair :=
  ⟨h.val_mem.toLp _,h.der_mem.toLp _⟩

theorem Test.size (h : Test f) : size h.jet = energy f := by
  have a := (memLp_two_iff_integrable_sq_norm h.val_mem.aestronglyMeasurable).mp h.val_mem
  have b := (memLp_two_iff_integrable_sq_norm h.der_mem.aestronglyMeasurable).mp h.der_mem
  unfold Gaussian.size energy density
  rw [integral_add a b,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [h.val_mem.coeFn_toLp] with x e
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun r : ℝ => ‖r‖^2) e
  apply integral_congr_ae
  filter_upwards [h.der_mem.coeFn_toLp] with x e
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun r : Space => ‖r‖^2) e

theorem Test.sub (a : Test f) (b : Test g) : Test (f-g) :=
  ⟨a.regular.sub b.regular,a.compact.sub b.compact⟩

theorem Test.jet_sub (a : Test f) (b : Test g) : (a.sub b).jet = a.jet - b.jet := by
  apply Prod.ext
  · exact a.val_mem.toLp_sub b.val_mem
  have e : _root_.gradient (f-g) = _root_.gradient f - _root_.gradient g := by
    funext x
    simp only [_root_.gradient,Pi.sub_apply,
      fderiv_sub (a.regular.differentiable (by simp) x) (b.regular.differentiable (by simp) x),
      map_sub]
  exact (MemLp.toLp_congr (a.sub b).der_mem _ (Filter.EventuallyEq.of_eq e)).trans (a.der_mem.toLp_sub b.der_mem)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
