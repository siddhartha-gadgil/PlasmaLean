/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPairedEquilibrium

/-! # A variational route to the shifted pressure isomorphism -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology
open scoped RealInnerProductSpace

variable {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem energy_solution (J : X →ₗ[ℝ] H) (inj : Function.Injective J)
    (f : X →ₗ[ℝ] ℝ) {C : ℝ} (bd : ∀ x, ‖f x‖ ≤ C * ‖J x‖) :
    ∃ w ∈ closure (Set.range J), ∀ x, ⟪w,J x⟫ = f x := by
  let e := LinearEquiv.ofInjective J inj
  let g := f.comp e.symm.toLinearMap
  have bound : ∀ u, ‖g u‖ ≤ C * ‖u‖ := by
    intro u
    obtain ⟨x,rfl⟩ := e.surjective u
    simpa only [g,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] using
      (show ‖f x‖ ≤ C * ‖e x‖ from bd x)
  obtain ⟨a,ha,_⟩ := exists_extension_norm_eq J.range (g.mkContinuous C bound)
  let v := (InnerProductSpace.toDual ℝ H).symm a
  let S := J.range.topologicalClosure
  have : CompleteSpace S := (isClosed_closure (s := (J.range : Set H))).completeSpace_coe
  let w := S.orthogonalProjectionOnto v
  refine ⟨w,w.property,fun x => ?_⟩
  have m : J x ∈ S := subset_closure (show J x ∈ J.range from ⟨x,rfl⟩)
  have h : ⟪v - (w : H),J x⟫ = 0 :=
    real_inner_comm _ _ |>.trans (Submodule.sub_starProjection_mem_orthogonal (K := S) v _ m)
  rw [inner_sub_left] at h
  rw [← sub_eq_zero.mp h,InnerProductSpace.toDual_symm_apply]
  exact (ha (e x)).trans (congrArg f (e.symm_apply_apply x))

/-- The shifted form is a Gram pairing. Regularity is required only of
weak solutions lying in the closure of the displacement image. -/
theorem PressureEstimates.of_energy [CompleteSpace X] [CompleteSpace Y]
    {L : X →L[ℝ] Y} {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0)
    (M : X →L[ℝ] Y) (approx : M ∈ closure {F : X →L[ℝ] Y | FiniteDimensional ℝ F.range})
    (J : X →ₗ[ℝ] H) (inj : Function.Injective J)
    {σ : ℝ} (nz : σ ≠ 0)
    (gram : ∀ x z, B x ((L - M) z) = σ * ⟪J z,J x⟫)
    (bound : ∀ y, ∃ C : ℝ, ∀ x, ‖B x y‖ ≤ C * ‖J x‖)
    (regular : ∀ y w, w ∈ closure (Set.range J) →
      (∀ x, ⟪w,J x⟫ = B x y) → w ∈ Set.range J) :
    PressureEstimates L B := by
  have one : Function.Injective (L - M) := by
    intro x y h
    apply sub_eq_zero.mp
    apply inj
    rw [map_zero,← inner_self_eq_zero (𝕜 := ℝ)]
    apply (mul_eq_zero.mp (show σ * ⟪J (x - y),J (x - y)⟫ = 0 from ?_)).resolve_left nz
    rw [← gram,map_sub (L - M),h,sub_self,map_zero]
  have onto : Function.Surjective (L - M) := by
    intro y
    obtain ⟨C,bd⟩ := bound y
    obtain ⟨w,m,hw⟩ := energy_solution J inj (σ⁻¹ • B.flip y)
      (C := ‖σ⁻¹‖ * C) (fun x => by
        rw [LinearMap.smul_apply,norm_smul,mul_assoc]
        exact mul_le_mul_of_nonneg_left (bd x) (norm_nonneg _))
    obtain ⟨z,rfl⟩ := regular (σ⁻¹ • y) w m (fun x => by rw [map_smul]; exact hw x)
    refine ⟨z,sub_eq_zero.mp (sep _ fun x => ?_)⟩
    rw [map_sub,gram,sub_eq_zero]
    rw [hw,LinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ nz]
    rfl
  refine Or.inl ⟨L - M,?_,by rwa [sub_sub_cancel]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective (L - M) (LinearMap.ker_eq_bot.mpr one)
    (LinearMap.range_eq_top.mpr onto),rfl⟩

end PlasmaLean.Circular.Construction.Flow.Persist
