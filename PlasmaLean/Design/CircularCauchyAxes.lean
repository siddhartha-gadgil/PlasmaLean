/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyExtension

/-! # Selecting graph coordinates for an immersed plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy
open Fields

theorem choose_axes (D : Plane →L[ℝ] Space) (inj : Function.Injective D) :
    ∃ e : Space ≃ₗᵢ[ℝ] Space, Function.Injective (fun v => horizontal (e (D v))) := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, ∀ v, D v ≠ EuclideanSpace.single j 1 := by
    by_contra! hs
    choose u hu using hs
    have sur : Function.Surjective D := by
      intro v
      refine ⟨∑ i, v i • u i,?_⟩
      simp only [map_sum,map_smul,hu]
      ext i
      simp [Pi.single_apply]
    have le := LinearMap.finrank_le_finrank_of_surjective (f := D.toLinearMap) sur
    simp [Space,Module.finrank_prod] at le
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j 2)
  have rot : e (EuclideanSpace.single j 1) = EuclideanSpace.single 2 1 := by
    unfold e
    rw [LinearIsometryEquiv.piLpCongrLeft_single,Equiv.swap_apply_left]
  refine ⟨e,?_⟩
  intro v w eq
  have zero : horizontal (e (D (v-w))) = 0 := by rw [map_sub,map_sub,map_sub,sub_eq_zero]; exact eq
  let t := e (D (v-w)) 2
  have vert : D (v-w) = t • EuclideanSpace.single j 1 := by
    apply e.injective
    rw [map_smul,rot]
    have h0 : e (D (v-w)) 0 = 0 := congrArg Prod.fst zero
    have h1 : e (D (v-w)) 1 = 0 := congrArg Prod.snd zero
    ext i
    fin_cases i <;> simp [-map_sub,t,h0,h1]
  by_cases ht : t = 0
  · rw [ht,zero_smul] at vert
    exact inj (sub_eq_zero.mp (by rwa [map_sub] at vert))
  · exact (hj (t⁻¹ • (v-w)) (by rw [map_smul,vert,inv_smul_smul₀ ht])).elim

end PlasmaLean.Circular.Construction.Flow.Cauchy
