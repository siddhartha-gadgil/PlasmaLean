/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTiltGraph

/-! # Comparing two pressure graphs in the first graph's straight coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.TiltGraph

open Real

variable {H V G U : ℝ × ℝ → ℝ → ℝ} {l L ω η b e : ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph G U l L η e)
    {Z : ℝ × ℝ → ℝ}

def pull (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) := (Z q,q.2)

theorem pullback_periods (ax : ∀ q : ℝ × ℝ, X.A (Z q,q.2) = q.1)
    (xa : ∀ q : ℝ × ℝ, Z (X.A q,q.2) = q.1) :
    let v := (Y.F-X.F) ∘ pull Z
    let a := (Y.A-X.A) ∘ pull Z
    (∀ x y, v (x+2*π,y) = v (x,y)+2*π*(e-b)) ∧
    (∀ x y, v (x,y+2*π) = v (x,y)+2*π*(Y.c-X.c)) ∧
    (∀ x y, a (x+2*π,y) = a (x,y)) ∧
    ∀ x y, a (x,y+2*π) = a (x,y) := by
  have za (x y) : Z (x+2*π,y) = Z (x,y)+2*π := by
    have h := xa (Z (x,y)+2*π,y)
    simp only [X.pa,show X.A (Z (x,y),y) = x from ax (x,y)] at h
    exact h
  have zu (x y) : Z (x,y+2*π) = Z (x,y) := by
    have h := xa (Z (x,y),y+2*π)
    simp only [X.pu,show X.A (Z (x,y),y) = x from ax (x,y)] at h
    exact h
  dsimp only [Function.comp_apply,pull,Pi.sub_apply]
  refine ⟨?_,?_,?_,?_⟩ <;> intro x y <;>
    simp only [za,zu,Y.fa,Y.fu,X.fa,X.fu,Y.pa,Y.pu,X.pa,X.pu] <;> ring

private theorem split_dir (L : ℝ × ℝ →L[ℝ] ℝ) (t : ℝ) :
    L (t,1) = L (0,1) + t * L (1,0) := by
  rw [show (t,(1:ℝ)) = (0,1) + t • ((1,0) : ℝ × ℝ) by simp, map_add, map_smul]
  rfl

theorem pullback_velocity (hl : 0 < l) (cZ : ContDiff ℝ 1 Z)
    (ax : ∀ q : ℝ × ℝ, X.A (Z q,q.2) = q.1) (q : ℝ × ℝ) :
    fderiv ℝ Z q (ω,1) = V (pull Z q) (X.mom (pull Z q)) := by
  have eq : X.A ∘ pull Z = Prod.fst := funext ax
  have d := ((X.ca.differentiable one_ne_zero (pull Z q)).hasFDerivAt.comp q
    ((cZ.differentiable one_ne_zero q).hasFDerivAt.prodMk hasFDerivAt_snd)).fderiv
  have dr : fderiv ℝ X.A (pull Z q) (fderiv ℝ Z q (ω,1),1) = ω := by
    change fderiv ℝ (X.A ∘ pull Z) q = _ at d
    rw [eq,hasFDerivAt_fst.fderiv] at d
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (ω,1)) d.symm
  rw [split_dir] at dr
  apply mul_right_cancel₀ (hl.trans_le (X.bound (pull Z q)).1).ne'
  unfold mom
  linarith [X.flow (pull Z q)]

theorem pullback (hl : 0 < l) (cZ : ContDiff ℝ 1 Z)
    (ax : ∀ q : ℝ × ℝ, X.A (Z q,q.2) = q.1) (q : ℝ × ℝ) :
    let v := (Y.F-X.F) ∘ pull Z
    let a := (Y.A-X.A) ∘ pull Z
    let z := pull Z q
    fderiv ℝ v q (ω,1) = -(G z (Y.mom z)-H z (Y.mom z)) -
      (H z (Y.mom z)-H z (X.mom z)-V z (X.mom z)*(Y.mom z-X.mom z)) ∧
    fderiv ℝ a q (ω,1) = η-ω - Y.jac z*(U z (Y.mom z)-V z (X.mom z)) ∧
    fderiv ℝ v q (1,0) = fderiv ℝ Z q (1,0)*(Y.mom z-X.mom z) := by
  intro v a z
  have cp := (cZ.differentiable one_ne_zero q).hasFDerivAt.prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have dv := (((Y.cf.differentiable one_ne_zero z).hasFDerivAt.sub
    (X.cf.differentiable one_ne_zero z).hasFDerivAt).comp q cp).fderiv
  have da := (((Y.ca.differentiable one_ne_zero z).hasFDerivAt.sub
    (X.ca.differentiable one_ne_zero z).hasFDerivAt).comp q cp).fderiv
  change fderiv ℝ v q = _ at dv
  change fderiv ℝ a q = _ at da
  rw [dv,da]
  have snd (q : ℝ × ℝ) : ContinuousLinearMap.snd ℝ ℝ ℝ q = q.2 := rfl
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    snd,sub_apply,
    X.pullback_velocity hl cZ ax q]
  have col (L : ℝ × ℝ →L[ℝ] ℝ) (t : ℝ) : L (t,0) = t*L (1,0) := by
    rw [show (t,(0:ℝ)) = t • ((1,0) : ℝ × ℝ) by simp,map_smul]
    rfl
  let t := V (pull Z q) (X.mom (pull Z q))
  rw [split_dir _ t,split_dir _ t,split_dir _ t,split_dir _ t,X.hj,Y.hj,
    col _ (fderiv ℝ Z q (1,0)),col _ (fderiv ℝ Z q (1,0))]
  simp only [t,mom,jac,z]
  refine ⟨by ring,?_,by ring⟩
  linarith [X.flow (pull Z q),Y.flow (pull Z q)]

end PlasmaLean.Circular.CoilControl.TiltGraph
