/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveLimit
public import PlasmaLean.Design.CircularMovingGraphRelCapTransportKick

/-! # Product rules for joint space, time and momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

def proj : Domain →L[ℝ] Space :=
  (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)

def embed : Space →L[ℝ] Domain :=
  (ContinuousLinearMap.inr ℝ ℝ Point).comp (ContinuousLinearMap.inr ℝ Space Space)

def sliceP (φ : Domain → ℝ) (z : Domain) (p : Space) := φ (z.1,z.2.1,p)

def grad (φ : Domain → ℝ) (z : Domain) := (fderiv ℝ φ z).comp embed

variable {φ : Domain → ℝ} {b : ℝ} {z : Domain}

theorem mask_smooth (l : 0 < b) {n : ℕ∞ω} (n' : n ≤ (∞ : ℕ∞ω))
    (h : ∀ z : Domain, z.2.2 ≠ 0 → ContDiffAt ℝ n φ z) :
    ContDiff ℝ n (mask b φ) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases p : z.2.2 = 0
  · have u : ‖proj z‖ < b := by change ‖z.2.2‖ < b; rwa [p,norm_zero]
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [proj.continuous.norm.continuousAt.eventually (gt_mem_nhds u)] with x g
    change ‖x.2.2‖ < b at g
    rw [mask,vanish l (le_of_lt g),zero_mul]
  · exact (((smooth l).of_le n').comp proj.contDiff).contDiffAt.mul (h z p)

theorem mask_compact (b : ℝ) (k : HasCompactSupport φ) : HasCompactSupport (mask b φ) :=
  by
    rw [show mask b φ = (fun z : Domain => χ b z.2.2) * φ by rfl]
    exact k.mul_left

theorem mask_vanish (l : 0 < b) (φ : Domain → ℝ) (u : ‖z.2.2‖ ≤ b) : mask b φ z = 0 := by
  rw [mask,vanish l u,zero_mul]

theorem dmask (l : 0 < b) (h : DifferentiableAt ℝ φ z) :
    fderiv ℝ (mask b φ) z = χ b z.2.2 • fderiv ℝ φ z +
      φ z • (fderiv ℝ (χ b) z.2.2).comp proj := by
  have a := (((smooth l).differentiable (by simp) (proj z)).hasFDerivAt.comp z proj.hasFDerivAt)
  exact (a.mul h.hasFDerivAt).fderiv

theorem grad_slice (h : DifferentiableAt ℝ φ z) :
    grad φ z = fderiv ℝ (sliceP φ z) z.2.2 := by
  have e : HasFDerivAt (fun p => (z.1,z.2.1,p)) embed z.2.2 :=
    (hasFDerivAt_prodMk_right z.1 z.2).comp z.2.2 (hasFDerivAt_prodMk_right z.2.1 z.2.2)
  exact (h.hasFDerivAt.comp z.2.2 e).fderiv.symm

theorem grad_mask (l : 0 < b) (h : DifferentiableAt ℝ φ z) :
    grad (mask b φ) z = χ b z.2.2 • grad φ z + φ z • fderiv ℝ (χ b) z.2.2 := by
  unfold grad
  rw [dmask l h]
  ext p
  rfl

theorem grad_error (l : 0 < b) (h : DifferentiableAt ℝ φ z) :
    |‖grad (mask b φ) z‖ - χ b z.2.2 * ‖grad φ z‖| ≤ |φ z| * cost b z := by
  have v := abs_norm_sub_norm_le (grad (mask b φ) z) (χ b z.2.2 • grad φ z)
  simpa only [grad_mask l h,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
    (range b z.2.2).1,Real.norm_eq_abs,abs_of_nonneg (range b z.2.2).1,cost] using v

theorem measurable_grad (φ : Domain → ℝ) : Measurable (grad φ) :=
  (continuous_id.clm_comp (continuous_const (y := embed))).measurable.comp
    (measurable_fderiv ℝ φ)

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
