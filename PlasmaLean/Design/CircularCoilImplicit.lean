/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Exact correction of a nearby incident field by shape and current changes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Filter Topology ContinuousLinearMap

variable {X H Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {F : X × H → Y} {h : H} {L : X →L[ℝ] Y}
  {D : H →L[ℝ] Y} {J : Z →L[ℝ] H}

/-- Vary both the incident field and the controls. At the base no current
correction is needed, so the derivative in the correction variables only
depends on the original control operator. -/
theorem implicit_moving
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F (L.coprod D) (0,h))
    (bij : Function.Bijective (L.coprod (D.comp J))) :
    ∃ g : (H × (Z →L[ℝ] H)) → X × Z, g (h,J) = 0 ∧ ContinuousAt g (h,J) ∧
      ∀ᶠ p in 𝓝 (h,J), F ((g p).1, p.1 + p.2 (g p).2) = 0 := by
  let A := fun p : (H × (Z →L[ℝ] H)) × X × Z => (p.2.1, p.1.1 + p.1.2 p.2.2)
  let u : (H × (Z →L[ℝ] H)) × X × Z := ((h,J),0)
  have au : A u = (0,h) := by
    change ((0 : X), h + J 0) = _
    rw [map_zero,add_zero]
  have d : HasStrictFDerivAt F (L.coprod D) (A u) := by
    rw [au]
    exact hf.hasStrictFDerivAt df one_ne_zero
  have ca : ContDiff ℝ 1 A := by unfold A; fun_prop
  have p := d.comp u (ca.contDiffAt.hasStrictFDerivAt
    ((ca.differentiable one_ne_zero) u).hasFDerivAt one_ne_zero)
  let I := inr ℝ (H × (Z →L[ℝ] H)) (X × Z)
  have inv : (((L.coprod D).comp (fderiv ℝ A u)).comp I).IsInvertible := by
    let b := fun w => u + I w
    have db : HasFDerivAt b I 0 := I.hasFDerivAt.const_add u
    have bu : b 0 = u := by simp [b]
    have da := ((ca.differentiable one_ne_zero) (b 0)).hasFDerivAt.comp 0 db
    have db' : HasFDerivAt (A ∘ b) ((fst ℝ X Z).prod (J.comp (snd ℝ X Z))) 0 := by
      have e : A ∘ b = fun w : X × Z => (w.1, h + J w.2) := by
        funext w
        change (((0 : X) + w.1), h + 0 + (J + 0) (0 + w.2)) = _
        simp
      rw [e]
      exact (fst ℝ X Z).hasFDerivAt.prodMk ((J.comp (snd ℝ X Z)).hasFDerivAt.const_add h)
    rw [bu] at da
    have eq : ((L.coprod D).comp (fderiv ℝ A u)).comp I = L.coprod (D.comp J) := by
      rw [ContinuousLinearMap.comp_assoc, da.unique db']
      rfl
    rw [eq]
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr bij.1)
      (LinearMap.range_eq_top.mpr bij.2), rfl⟩
  refine ⟨p.implicitFunctionOfProdDomain inv,
    (p.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv).self_of_nhds.mp rfl,
    (p.hasStrictFDerivAt_implicitFunctionOfProdDomain inv).continuousAt, ?_⟩
  filter_upwards [p.eventually_apply_implicitFunctionOfProdDomain inv] with y hy
  exact hy.trans ((congrArg F au).trans base)

/-- The fixed family of correcting coils also suffices when only the incident field moves. -/
theorem implicit_correction
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F (L.coprod D) (0,h))
    (bij : Function.Bijective (L.coprod (D.comp J))) :
    ∃ g : H → X × Z, g h = 0 ∧ ContinuousAt g h ∧
      ∀ᶠ y in 𝓝 h, F ((g y).1, y + J (g y).2) = 0 := by
  obtain ⟨g,zero,cont,eq⟩ := implicit_moving hf base df bij
  have c : ContinuousAt (fun y => (y,J)) h := by fun_prop
  exact ⟨fun y => g (y,J),zero,cont.comp (f := fun y => (y,J)) c,c.eventually eq⟩

end PlasmaLean.Circular.CoilControl
