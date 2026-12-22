/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallNearIdentity
public import PlasmaLean.Design.CircularWallShellEndpoints

/-! # Writing a surface lift as a periodic normal graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.height_lift (i : CurvedFace) {f : Plane → BoxPoint} {d : ℝ}
    (cf : ContDiff ℝ 1 f)
    (per : ∀ p : Plane, (p = (2*π,0) ∨ p = (0,2*π)) → ∀ q, f (q+p) = f q + (0,p))
    (small : ∀ q, (f q).1 ∈ Ioo 0 d)
    (der : ∀ q, ‖fderiv ℝ (fun x => (f x).2) q - ContinuousLinearMap.id ℝ Plane‖ ≤ 1/2) :
    ∃ b : Label, Height b d ∧ range (i.tube ∘ f) = range (fun q => i.tube (b q,q)) := by
  obtain ⟨e,he,ce⟩ := near_identity cf.snd der
  let b : Label := fun q => (f (e.symm q)).1
  have periodic (p : Plane) (hp : p = (2*π,0) ∨ p = (0,2*π)) :
      Function.Periodic b p := by
    intro q
    have inv : e.symm (q+p) = e.symm q+p := by
      apply e.injective
      rw [e.apply_symm_apply,he,per p hp,Prod.snd_add,← he,e.apply_symm_apply]
    simp [b,inv,per p hp]
  refine ⟨b,⟨cf.fst.comp ce,?_,?_,fun q => small (e.symm q)⟩,?_⟩
  · intro x y
    simpa using periodic (2*π,0) (Or.inl rfl) (x,y)
  · intro x y
    simpa using periodic (0,2*π) (Or.inr rfl) (x,y)
  · have eq : (i.tube ∘ f) ∘ e.symm = fun q => i.tube (b q,q) := by
      funext q
      apply congrArg i.tube
      exact Prod.ext rfl ((he _).symm.trans (e.apply_symm_apply q))
    rw [← eq,e.symm.surjective.range_comp]

end PlasmaLean.Circular.Construction.Flow.Persist
