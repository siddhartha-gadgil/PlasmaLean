/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFacePairing

/-! # Outer tests from physical field responses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

/-- The two outer pressure tests required by StackData. The first
response must realize the derivative of the weighted displacement.
The second is the linked field plus an exact boundary correction. -/
theorem outer_tests {T : Type*} (μ : ℝ) {g : Label} (cg : ContDiff ℝ 2 g)
    (ga : ∀ x y, g (x+2*π,y) = g (x,y)) (gu : ∀ x y, g (x,y+2*π) = g (x,y))
    {R : T → ℝ} {m : ℝ}
    (pressureResponse : ∃ (B : Space → Space) (t : T),
      (∀ q, torusForm B i.R i.z q =
        fderiv ℝ (fun z => fderiv ℝ (i.fluxWeight*g) z (i.ω,1)) q) ∧ i.pressureResponse g B = R t)
    (link : ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (i.toTestFace.map q)) ∧
      i.pressureResponse g (linkField μ 1 + gradient φ) = m) :
    ∃ (w ρ v : ℝ × ℝ → ℝ) (test : T),
      (∀ z, w z = ρ z * g z) ∧ (∀ z, 0 < ρ z) ∧
      ContDiff ℝ 2 w ∧ (∀ x y, w (x+2*π,y) = w (x,y)) ∧ (∀ x y, w (x,y+2*π) = w (x,y)) ∧
      ContDiff ℝ 1 v ∧ (∀ x y, v (x+2*π,y) = v (x,y)) ∧ (∀ x y, v (x,y+2*π) = v (x,y)) ∧
      (let u := fun z => fderiv ℝ w z (i.ω,1)
       (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, w (x,y) * fderiv ℝ u (x,y) (i.ω,1)) =
        R test) ∧
      (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
        w (x,y) * (torusForm (linkField μ 1) i.R i.z (x,y) (i.ω,1) +
          fderiv ℝ v (x,y) (i.ω,1))) = m := by
  obtain ⟨B,t,pull,test⟩ := pressureResponse
  obtain ⟨φ,reg,eq⟩ := link
  obtain ⟨cw,wa,wu⟩ := i.weighted cg ga gu
  refine ⟨i.fluxWeight*g,i.fluxWeight,φ ∘ i.toTestFace.map,t,fun _ => rfl,
    i.fluxWeight_pos,cw,wa,wu,?_,?_,?_,(i.response_test g _ B pull).trans test,?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun q => (reg q).comp q (i.ak q trivial).contDiffAt
  · intro x y
    exact congrArg φ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y))
  · intro x y
    exact congrArg φ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))
  · refine (i.response_link g _ μ _ ?_).trans eq
    intro q
    have diff : ∀ p ∈ range i.toTestFace.map, DifferentiableAt ℝ φ p := by
      rintro _ ⟨p,rfl⟩
      exact (reg p).differentiableAt one_ne_zero
    rw [← i.pull_gradient φ diff q]
    apply ContinuousLinearMap.ext
    intro v
    simp only [torusForm,ContinuousLinearMap.comp_apply,Pi.add_apply,add_apply,innerSL_apply_apply,
      inner_add_left]

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
