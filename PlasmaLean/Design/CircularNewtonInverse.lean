/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGapDefs

/-! # Inverting a lifted angular label close to the identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set

/-- A small perturbation of the first projection gives a global change of
angular label with the second coordinate fixed. -/
theorem label_inverse {X : ℝ × ℝ → ℝ} (cx : ContDiff ℝ 1 X)
    (small : ∀ z, ‖fderiv ℝ X z - ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1/2) :
    ∃ A : ℝ × ℝ → ℝ, ContDiff ℝ 1 A ∧ (∀ z : ℝ × ℝ, X (A z,z.2) = z.1) ∧
      ∀ z : ℝ × ℝ, A (X z,z.2) = z.1 := by
  let F := fun z : ℝ × ℝ => (X z,z.2)
  let E := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have dx := cx.differentiable one_ne_zero
  have app : ApproximatesLinearOn F (E : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) univ (1/2) := by
    intro x _ y _
    have h := (convex_univ : Convex ℝ (univ : Set (ℝ × ℝ))).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => dx z) (fun z _ => small z) (mem_univ y) (mem_univ x)
    rw [Prod.norm_def]
    change max ‖X x - X y - (x.1 - y.1)‖ ‖x.2 - y.2 - (x.2 - y.2)‖ ≤ _
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _)]
    simpa using h
  let H := app.toHomeomorph F (Or.inr (by norm_num [E]))
  have inv (z : ℝ × ℝ) : ∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      HasFDerivAt H (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) z := by
    let L := (fderiv ℝ X z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have inj : Function.Injective L := by
      intro u v eq
      have e : L (u-v) = 0 := by rw [map_sub,eq,sub_self]
      have e₁ : fderiv ℝ X z (u-v) = 0 := congrArg Prod.fst e
      have e₂ : (u-v).2 = 0 := congrArg Prod.snd e
      have h := ((fderiv ℝ X z - ContinuousLinearMap.fst ℝ ℝ ℝ).le_of_opNorm_le
        (small z) (u-v))
      rw [sub_apply,e₁,zero_sub,norm_neg] at h
      change ‖(u-v).1‖ ≤ _ at h
      have hn : ‖u-v‖ = ‖(u-v).1‖ := by
        rw [Prod.norm_def,e₂,norm_zero,max_eq_left (norm_nonneg _)]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u-v)]))
    have sur := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
    refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr sur), ?_⟩
    exact (dx z).hasFDerivAt.prodMk hasFDerivAt_snd
  choose D hd using inv
  have ci := H.contDiff_symm (f₀' := D) hd (show ContDiff ℝ 1 F from cx.prodMk contDiff_snd)
  refine ⟨fun z => (H.symm z).1, ci.fst, ?_, fun z => congrArg Prod.fst (H.symm_apply_apply z)⟩
  intro z
  have eq := congrArg Prod.snd (H.apply_symm_apply z)
  change (H.symm z).2 = z.2 at eq
  change X ((H.symm z).1,z.2) = z.1
  rw [← eq,Prod.mk.eta]
  exact congrArg Prod.fst (H.apply_symm_apply z)

end PlasmaLean.Circular.CoilControl.Newton
