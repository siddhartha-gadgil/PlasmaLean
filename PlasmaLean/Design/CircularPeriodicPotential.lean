/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPullForm

/-! # Periodicity of a primitive on a convex domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Filter Topology

theorem periodic_potential {U : Set Plane} {v : Plane} {S : Plane → ℝ}
    {L : Plane → Plane →L[ℝ] ℝ} (cv : Convex ℝ U) (add : ∀ x ∈ U, x + v ∈ U)
    (per : Function.Periodic L v) (der : ∀ x ∈ U, HasFDerivAt S (L x) x)
    {q : Plane} (mem : q ∈ U) (zero : S (q+v) = S q) :
    ∀ x ∈ U, S (x+v) = S x := by
  have d (x) (hx : x ∈ U) : HasFDerivAt (fun y => S (y+v) - S y) (0 : Plane →L[ℝ] ℝ) x := by
    have e : DifferentiableAt ℝ (fun y => S (y+v)) x :=
      (differentiableAt_comp_add_right v).mpr (der _ (add x hx)).differentiableAt
    have sub := e.hasFDerivAt.fun_sub (der x hx)
    rwa [fderiv_comp_add_right,(der _ (add x hx)).fderiv,per x,sub_self] at sub
  intro x hx
  have bd := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (d t ht).differentiableAt)
    (C := 0) (fun t ht => by rw [(d t ht).fderiv,norm_zero]) mem hx
  simpa [zero,sub_eq_zero] using bd

theorem pullForm_period {T : Plane → Plane} {B : Plane → ℝ} {v : Plane}
    (rot : ∀ x, T (x+v) = T x + v) (per : Function.Periodic B v) :
    Function.Periodic (pullForm T B) v := by
  intro x
  unfold pullForm
  rw [rot,per,per,← fderiv_comp_add_right,funext rot,fderiv_add_const]

end PlasmaLean.Circular.Construction.Flow
