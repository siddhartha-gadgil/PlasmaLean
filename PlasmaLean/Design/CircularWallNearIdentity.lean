/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBarrierEndpoints

/-! # Global inversion of planar maps close to the identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist





theorem near_identity {g : Plane → Plane} (cg : ContDiff ℝ 1 g)
    (small : ∀ x, ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ Plane‖ ≤ 1/2) :
    ∃ e : Plane ≃ₜ Plane, (∀ x, e x = g x) ∧ ContDiff ℝ 1 e.symm := by
  let E := ContinuousLinearEquiv.refl ℝ Plane
  have dg := cg.differentiable one_ne_zero
  have app : ApproximatesLinearOn g (E : Plane →L[ℝ] Plane) univ (1/2) := by
    intro x _ y _
    have h := (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => dg z) (fun z _ => small z) (mem_univ y) (mem_univ x)
    simpa [E] using h
  let e := app.toHomeomorph g (Or.inr (by norm_num [E]))
  have inv (x : Plane) : ∃ D : Plane ≃L[ℝ] Plane, HasFDerivAt e (D : Plane →L[ℝ] Plane) x := by
    let L := fderiv ℝ g x
    have inj : Function.Injective L := by
      intro u v eq
      have z : L (u-v) = 0 := by rw [map_sub,eq,sub_self]
      have h := (L - ContinuousLinearMap.id ℝ Plane).le_of_opNorm_le (small x) (u-v)
      rw [sub_apply,z,zero_sub,norm_neg,ContinuousLinearMap.id_apply] at h
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))
    have sur := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr sur),(dg x).hasFDerivAt⟩
  choose D hd using inv
  exact ⟨e,fun _ => rfl,e.contDiff_symm (f₀' := D) hd cg⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
