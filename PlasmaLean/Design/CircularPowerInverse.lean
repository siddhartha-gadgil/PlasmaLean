/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareExistence


/-! # Analyticity of the inverse angular label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

theorem analytic_label_inverse {X A : Label} (cx : AnalyticOnNhd ℝ X Set.univ)
    (ca : ContDiff ℝ 1 A) (xa : ∀ z : ℝ × ℝ, X (A z,z.2) = z.1)
    (ax : ∀ z : ℝ × ℝ, A (X z,z.2) = z.1) : AnalyticOnNhd ℝ A Set.univ := by
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun z => (X z,z.2)
      invFun := fun z => (A z,z.2)
      left_inv := fun z => Prod.ext (ax z) rfl
      right_inv := fun z => Prod.ext (xa z) rfl
      continuous_toFun := cx.continuous.prodMk continuous_snd
      continuous_invFun := ca.continuous.prodMk continuous_snd }
  have an (x : ℝ × ℝ) : AnalyticAt ℝ e x := (cx x (Set.mem_univ _)).prod analyticAt_snd
  have diff : Differentiable ℝ e.symm := (ca.differentiable one_ne_zero).prodMk differentiable_snd
  intro z _
  let L := fderiv ℝ e (e.symm z)
  let M := fderiv ℝ e.symm z
  have d : HasFDerivAt e L (e.symm z) := (an _).differentiableAt.hasFDerivAt
  have m : HasFDerivAt e.symm M z := (diff z).hasFDerivAt
  have left : Function.LeftInverse M L := by
    have m' : HasFDerivAt e.symm M (e (e.symm z)) := by rwa [e.apply_symm_apply]
    have h := m'.comp (e.symm z) d
    rw [show e.symm ∘ e = id from funext e.symm_apply_apply] at h
    exact fun v => DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v
  have right : Function.RightInverse M L := by
    have h := d.comp z m
    rw [show e ∘ e.symm = id from funext e.apply_symm_apply] at h
    exact fun v => DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v
  let i := ContinuousLinearEquiv.ofContinuousLinearMap L M
    (ContinuousLinearMap.ext right) (ContinuousLinearMap.ext left)
  have inv : AnalyticAt ℝ e.symm z :=
    e.toOpenPartialHomeomorph.analyticAt_symm (a := z) (i := i) (Set.mem_univ _) (an _) rfl
  exact analyticAt_fst.comp inv

end PlasmaLean.Circular.CoilControl.Newton
