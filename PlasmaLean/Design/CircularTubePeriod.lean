/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubePatch


/-! # Periodicity of the return map estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open CircleEquation

theorem Patch.periodic {P : Angles → Angles} {q : Angles → ℂ}
    (ret : ∀ a, P (a+((2*π,0):Angles)) = P a + ((2*π,0):Angles))
    (den : Function.Periodic q ((2*π,0):Angles)) (B : ℝ) :
    Function.Periodic (fun y => Patch P q y B) ((2*π,0):Angles) := by
  let v : Angles := (2*π,0)
  have df : Function.Periodic (fderiv ℂ P) v := by
    intro z
    rw [← fderiv_comp_add_right,funext ret,fderiv_add_const]
  intro y
  have dp : DifferentiableAt ℂ P (y+v) ↔ DifferentiableAt ℂ P y := by
    rw [← differentiableAt_comp_add_right,funext ret,differentiableAt_add_const_iff]
  have dd : DifferentiableAt ℂ (fderiv ℂ P) (y+v) ↔ DifferentiableAt ℂ (fderiv ℂ P) y := by
    rw [← differentiableAt_comp_add_right,funext df]
  have dq : DifferentiableAt ℂ q (y+v) ↔ DifferentiableAt ℂ q y := by
    rw [← differentiableAt_comp_add_right,funext den]
  have ddf : fderiv ℂ (fderiv ℂ P) (y+v) = fderiv ℂ (fderiv ℂ P) y := by
    rw [← fderiv_comp_add_right,funext df]
  have dqf : fderiv ℂ q (y+v) = fderiv ℂ q y := by
    rw [← fderiv_comp_add_right,funext den]
  change Patch P q (y+v) B = Patch P q y B
  apply propext
  constructor
  · intro h
    exact ⟨dp.mp h.dp,dd.mp h.dd,dq.mp h.dq,by rw [← den y]; exact h.nz,by rw [← df y]; exact h.ret,
      by rw [← ddf]; exact h.second,by rw [← den y]; exact h.den,by rw [← den y]; exact h.inv,
      by rw [← dqf]; exact h.grad,by
        have law := h.law
        rw [df y,den y,ret y,den (P y)] at law
        exact law⟩
  · intro h
    exact ⟨dp.mpr h.dp,dd.mpr h.dd,dq.mpr h.dq,by rw [den y]; exact h.nz,
      by rw [df y]; exact h.ret,by rw [ddf]; exact h.second,by rw [den y]; exact h.den,
      by rw [den y]; exact h.inv,by rw [dqf]; exact h.grad,
      by rw [df y,den y,ret y,den (P y)]; exact h.law⟩

end PlasmaLean.Circular.Construction.Flow.RotationSeries
