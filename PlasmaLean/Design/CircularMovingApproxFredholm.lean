/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingClosedFredholm

/-! # Index zero from approximation of an invertible perturbation by finite rank -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Module

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Reduce the dimensions of kernel and cokernel to rank-nullity on the range
of the finite-rank term. The endomorphism there is the restriction of `L U⁻¹`. -/
theorem finite_rank_fredholm {L U F : X →L[ℝ] Y} (hu : U.IsInvertible)
    (hf : FiniteDimensional ℝ F.range) (eq : L = U + F) :
    L.IsFredholm ∧ finrank ℝ L.ker = finrank ℝ (Y ⧸ L.range) := by
  have fred : L.IsFredholm := by
    rw [eq]
    exact hu.isFredholm.add_hasFiniteRange (show F.toLinearMap.range.FG from
      Submodule.FG.of_finite)
  refine ⟨fred,?_⟩
  have sub (x : X) : U x = L x - F x := by rw [eq,add_apply,add_sub_cancel_right]
  let T : F.range →ₗ[ℝ] F.range := LinearMap.id +
    F.toLinearMap.rangeRestrict.comp (U.inverse.toLinearMap.comp F.range.subtype)
  have te (y : F.range) : (T y : Y) = L (U.inverse y) := by
    change (y : Y) + F (U.inverse y) = _
    rw [eq,add_apply,hu.self_apply_inverse]
  have back (x : X) (hx : L x ∈ F.range) : U x ∈ F.range := by
    rw [sub]
    exact F.range.sub_mem hx ⟨x,rfl⟩
  let K : L.ker →ₗ[ℝ] F.range :=
    (U.toLinearMap.comp L.ker.subtype).codRestrict F.range fun x =>
      back x (by rw [show L x = 0 from x.property]; exact F.range.zero_mem)
  have inj : Function.Injective K := by
    intro x y h
    exact Subtype.ext (hu.injective (congrArg Subtype.val h))
  have kr : LinearMap.range K = LinearMap.ker T := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      rw [te]
      change L (U.inverse (U x)) = 0
      rw [hu.inverse_apply_self]
      exact x.property
    · intro h
      have m : L (U.inverse y) = 0 := by
        rw [← te,LinearMap.mem_ker.mp h]
        rfl
      exact ⟨⟨U.inverse y,m⟩,Subtype.ext (hu.self_apply_inverse y)⟩
  let Q : F.range →ₗ[ℝ] (Y ⧸ L.range) := L.range.mkQ.comp F.range.subtype
  have qtop : LinearMap.range Q = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    obtain ⟨y,rfl⟩ := L.range.mkQ_surjective z
    obtain ⟨x,rfl⟩ := hu.surjective y
    refine ⟨⟨-F x,F.range.neg_mem ⟨x,rfl⟩⟩,?_⟩
    change L.range.mkQ (-F x) = L.range.mkQ (U x)
    rw [sub,map_sub,show L.range.mkQ (L x) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩,zero_sub,map_neg]
  have qr : LinearMap.ker Q = LinearMap.range T := by
    ext y
    rw [LinearMap.mem_ker]
    change L.range.mkQ y = 0 ↔ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨⟨U x,back x (hx.symm ▸ y.property)⟩,?_⟩
      apply Subtype.ext
      rw [te]
      change L (U.inverse (U x)) = _
      rw [hu.inverse_apply_self]
      exact hx
    · rintro ⟨x,rfl⟩
      exact ⟨U.inverse x,(te x).symm⟩
  have a := T.finrank_range_add_finrank_ker
  have b := Q.finrank_range_add_finrank_ker
  rw [qtop,finrank_top,qr] at b
  rw [← kr,LinearMap.finrank_range_of_inj inj] at a
  omega

theorem approx_fredholm [CompleteSpace X] {L U : X →L[ℝ] Y} (hu : U.IsInvertible)
    (approx : L - U ∈ closure {F : X →L[ℝ] Y | FiniteDimensional ℝ F.range}) :
    L.IsFredholm ∧ finrank ℝ L.ker = finrank ℝ (Y ⧸ L.range) := by
  have near : ∀ᶠ F in 𝓝 (L - U), (L - F).IsInvertible := by
    have lim : Tendsto (fun F => L - F) (𝓝 (L-U)) (𝓝 U) := by
      have h := (show Continuous (fun F => L-F) from continuous_const.sub continuous_id).tendsto (L-U)
      rw [sub_sub_cancel] at h
      exact h
    exact lim.eventually hu.eventually_nhds
  obtain ⟨F,hf,inv⟩ := (mem_closure_iff_frequently.mp approx).and_eventually near |>.exists
  exact finite_rank_fredholm (F := F) inv hf (sub_add_cancel _ _).symm

theorem approx_index_zero [CompleteSpace X] {L U : X →L[ℝ] Y} (hu : U.IsInvertible)
    (approx : L - U ∈ closure {F : X →L[ℝ] Y | FiniteDimensional ℝ F.range}) :
    L.index = 0 := by
  rw [LinearMap.index_eq_finrank_sub]
  rw [(approx_fredholm hu approx).2,sub_self]

end PlasmaLean.Circular.Construction.Flow.Persist
