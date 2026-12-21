/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireField
public import PlasmaLean.Design.CircularCoilParam

/-! # Global smoothness of the regularized current and field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

variable {f : ℝ → ℝ} {γ : ℝ → Space} {K : Set Space}

theorem wireWeight_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wireWeight f) := by
  have d : ContDiff ℝ ∞ (deriv f) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := (1:ℝ)))
  unfold wireWeight
  fun_prop

private theorem velocity (ok : LoopOK K γ) : ContDiff ℝ ∞ (deriv γ) :=
  (ok.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := (1:ℝ)))

theorem wireField_smooth (hf : ContDiff ℝ ∞ f) (ok : LoopOK K γ) (μ b : ℝ) :
    ContDiff ℝ ∞ (wireField f μ b γ) := by
  let F := fun p : Space × ℝ => cross (deriv γ p.2) (wireKernel f (p.1 - γ p.2))
  have sm : ContDiff ℝ ∞ F :=
    (crossBilinear.contDiff.comp ((velocity ok).comp contDiff_snd)).clm_apply
      ((wireKernel_smooth hf).comp (contDiff_fst.sub (ok.1.comp contDiff_snd)))
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact (contDiffAt_const (c := μ*b/(4*π))).smul (param_smooth (a := 0) (b := 2*π)
    (x := x) isOpen_univ sm.contDiffOn (fun _ _ => mem_univ _))

theorem wireCurrent_smooth (hf : ContDiff ℝ ∞ f) (ok : LoopOK K γ) (b : ℝ) :
    ContDiff ℝ ∞ (wireCurrent f b γ) := by
  let F := fun p : Space × ℝ => wireWeight f (‖p.1 - γ p.2‖^2) • deriv γ p.2
  have sm : ContDiff ℝ ∞ F :=
    ((wireWeight_smooth hf).comp ((contDiff_fst.sub (ok.1.comp contDiff_snd)).norm_sq ℝ)).smul
      ((velocity ok).comp contDiff_snd)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact (contDiffAt_const (c := b/(4*π))).smul (param_smooth (a := 0) (b := 2*π)
    (x := x) isOpen_univ sm.contDiffOn (fun _ _ => mem_univ _))

end PlasmaLean.Circular.CoilControl
