/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Separating the two periods of a lifted trace potential -/

@[expose] public section
namespace PlasmaLean.Circular.CoilControl
open Real

theorem affine_part {F : ℝ × ℝ → ℝ} {b c : ℝ} (cf : ContDiff ℝ 1 F)
    (pa : ∀ x y, F (x+2*π,y) = F (x,y)+2*π*b)
    (pu : ∀ x y, F (x,y+2*π) = F (x,y)+2*π*c) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ 1 v ∧ (∀ x y, v (x+2*π,y) = v (x,y)) ∧
      (∀ x y, v (x,y+2*π) = v (x,y)) ∧
      ∀ p d, fderiv ℝ F p d = b*d.1 + c*d.2 + fderiv ℝ v p d := by
  let L := b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ
  have le (p : ℝ × ℝ) : L p = b*p.1 + c*p.2 := rfl
  refine ⟨fun p => F p - L p, cf.sub L.contDiff,?_,?_,?_⟩
  · intro x y
    simp only [pa,le]
    ring
  · intro x y
    simp only [pu,le]
    ring
  · intro p d
    change fderiv ℝ F p d = b*d.1 + c*d.2 + fderiv ℝ (F - ⇑L) p d
    rw [(((cf.differentiable one_ne_zero p).hasFDerivAt).sub L.hasFDerivAt).fderiv]
    simp only [sub_apply,le]
    ring

end PlasmaLean.Circular.CoilControl
