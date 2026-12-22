/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCutEquivalence

/-! # Pullback of closed tests under a smooth homeomorphism -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology InnerProductSpace

open scoped ComplexConjugate

open MeasureTheory


theorem ClosedTest.pull {D : Set Space} {F : Space → Space} {Φ : Space ≃ₜ Space}
    (c : ClosedTest (Φ '' D) F) (reg : ContDiff ℝ 2 Φ) :
    ClosedTest D (fun x => (fderiv ℝ Φ x).adjoint (F (Φ x))) := by
  obtain ⟨U,op,sub,cf,zero⟩ := c
  have test : ClosedTest U F := ⟨U,op,Subset.rfl,cf,zero⟩
  let G := fun x => (fderiv ℝ Φ x).adjoint (F (Φ x))
  have loc (x : Space) (hx : x ∈ Φ ⁻¹' U) :
      ∃ g : Space → ℝ, ContDiffAt ℝ 2 g x ∧ G =ᶠ[𝓝 x] gradient g := by
    obtain ⟨f,hf⟩ := test.local_form (Φ x) hx
    have smooth : ContDiffAt ℝ 2 f (Φ x) := by
      rw [show (2 : WithTop ℕ∞) = ↑(1:ℕ) + 1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun z => innerSL ℝ (F z),⟨_,hf,?_⟩,?_⟩
      · intro z hz
        have e : fderiv ℝ f z = innerSL ℝ (F z) :=
          ContinuousLinearMap.ext fun v => (hz v).1
        dsimp only
        rw [← e]
        exact (hz 0).2.hasFDerivAt
      · simpa [Function.comp_def] using (innerSL ℝ (E := Space)).contDiff.contDiffAt.comp (Φ x)
          (cf.contDiffAt (op.mem_nhds hx))
    refine ⟨f ∘ Φ,smooth.comp x reg.contDiffAt,?_⟩
    filter_upwards [(Φ.continuous.continuousAt (x := x)).eventually hf] with y hy
    apply ext_inner_right ℝ
    intro v
    unfold G
    rw [ContinuousLinearMap.adjoint_inner_left,inner_gradient_left,
      fderiv_comp y (hy 0).2 (reg.differentiable (by norm_num) y),
      ContinuousLinearMap.comp_apply,(hy _).1]
  refine ⟨Φ ⁻¹' U,op.preimage Φ.continuous,fun x hx => sub (mem_image_of_mem Φ hx),?_,?_⟩
  · intro x hx
    obtain ⟨g,cg,eq⟩ := loc x hx
    have h : ContDiffAt ℝ 1 (gradient g) x :=
      (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
        (cg.fderiv_right (by norm_num))
    exact (h.congr_of_eventuallyEq eq).contDiffWithinAt
  · intro x hx
    obtain ⟨g,cg,eq⟩ := loc x hx
    change curlOp (fderiv ℝ G x) = 0
    rw [eq.fderiv_eq,QSLinear.curlOp_fderiv_gradient cg]

end PlasmaLean.Circular.Construction.Flow.Persist
