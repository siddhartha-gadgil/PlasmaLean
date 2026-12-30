/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditChoice
public import PlasmaLean.Design.CircularMovingTilt

/-! # Global straight labels from a positive angular derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PlasmaLean.Circular.CoilControl Real Set Filter Topology
namespace ReferenceAudit

variable {l L m M ω η b e : ℝ} {H V : ℝ × ℝ → ℝ → ℝ}
    (X : TiltGraph H V l L ω b) (Y : TiltGraph H V l L η e)

theorem label_bijective (pl : 0 < l) :
    Function.Bijective (fun z : ℝ × ℝ => (X.A z,z.2)) := by
  have mono (t : ℝ) : StrictMono (fun x : ℝ => X.A (x,t)) := by
    apply strictMono_of_deriv_pos
    intro x
    have c : HasDerivAt (fun y => X.A (y,t)) (fderiv ℝ X.A (x,t) (1,0)) x :=
      (X.ca.differentiable one_ne_zero (x,t)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    rw [c.deriv]
    exact pl.trans_le (X.bound _).1
  constructor
  · rintro ⟨x,t⟩ ⟨y,u⟩ h
    obtain ⟨a,rfl⟩ := Prod.mk.inj h
    exact Prod.ext ((mono t).injective a) rfl
  rintro ⟨a,t⟩
  let f (x : ℝ) := X.A (x,t)
  have per : Function.Periodic (fun x => f x-x) (2*π) := by
    intro x
    dsimp [f]
    rw [X.pa]
    ring
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos a (f 0)
  have d : f (2*π) = f 0 + 2*π := by simpa [f] using X.pa 0 t
  have b : a - n • (2*π) ∈ Icc (f 0) (f (2*π)) := d.symm ▸ Ico_subset_Icc_self h
  have c : Continuous f := X.ca.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨x,_,e⟩ := intermediate_value_Icc two_pi_pos.le c.continuousOn b
  refine ⟨(x+n • (2*π),t),Prod.ext ?_ rfl⟩
  have v := (per.zsmul n) x
  change f (x+n • (2*π)) - (x+n • (2*π)) = f x - x at v
  change f (x+n • (2*π)) = a
  linarith

theorem straight_labels (pl : 0 < l) :
    ∃ Z : ℝ × ℝ → ℝ, ContDiff ℝ 1 Z ∧ (∀ q : ℝ × ℝ, X.A (Z q,q.2) = q.1) ∧
      ∀ q : ℝ × ℝ, Z (X.A q,q.2) = q.1 := by
  let F (z : ℝ × ℝ) := (X.A z,z.2)
  have cf : ContDiff ℝ 1 F := X.ca.prodMk contDiff_snd
  have inv (z : ℝ × ℝ) : ∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      HasFDerivAt F (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) z := by
    let A := (fderiv ℝ X.A z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have inj : Function.Injective A := by
      intro x y eq
      have e : A (x-y) = 0 := by rw [map_sub,eq,sub_self]
      have e₁ : fderiv ℝ X.A z (x-y) = 0 := congrArg Prod.fst e
      have e₂ : (x-y).2 = 0 := congrArg Prod.snd e
      have a : x-y = (x-y).1 • ((1,0) : ℝ × ℝ) :=
        Prod.ext (by simp) (by simp [e₂])
      have k := pl.trans_le (X.bound z).1
      rw [a,map_smul,smul_eq_mul] at e₁
      exact sub_eq_zero.mp (Prod.ext ((mul_eq_zero.mp e₁).resolve_right k.ne') e₂)
    have sur := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj
    refine ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr sur),?_⟩
    exact (X.ca.differentiable one_ne_zero z).hasFDerivAt.prodMk hasFDerivAt_snd
  choose D hd using inv
  have op : IsOpenMap F := isOpenMap_of_hasStrictFDerivAt_equiv
    (f':=D) fun z => cf.contDiffAt.hasStrictFDerivAt (hd z) one_ne_zero
  let E := (Equiv.ofBijective F (label_bijective X pl)).toHomeomorphOfContinuousOpen cf.continuous op
  have ci := E.contDiff_symm (f₀':=D) hd cf
  refine ⟨fun z => (E.symm z).1,ci.fst,?_,fun z => congrArg Prod.fst (E.symm_apply_apply z)⟩
  intro z
  have eq := congrArg Prod.snd (E.apply_symm_apply z)
  change (E.symm z).2 = z.2 at eq
  rw [← eq,Prod.mk.eta]
  exact congrArg Prod.fst (E.apply_symm_apply z)

end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
