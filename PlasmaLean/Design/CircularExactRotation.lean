/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNested

/-! # Eliminating the circle translation while retaining the rotation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open CircleEquation
variable {τ s r : ℝ} {E : Plane → Plane}

theorem CircleSolutionWith.rotation {P : (ℝ → ℝ) → (ℝ → ℝ) → Prop}
    (sol : CircleSolutionWith P τ s r E) (hf : GoodFrequency τ s r)
    (hit : MeetsGraphs 1 5 (twistStep τ s E)) :
    ∃ (H : ℝ ≃ₜ ℝ) (V f : ℝ → ℝ), P H V ∧ Continuous V ∧
      (∀ t, H (t+2*π) = H t + 2*π) ∧ Function.Periodic V (2*π) ∧
      Continuous f ∧ Function.Periodic f (2*π) ∧ (∀ α, f α ∈ Icc 1 5) ∧
      (∀ t, f (H t) = r+V t) ∧ ∀ t, twistStep τ s E (H t,r+V t) =
        (H (t+shift τ s r),r+V (t+shift τ s r)) := by
  obtain ⟨H,V,c,prop,cv,per,pv,b,eq⟩ := sol
  let f := fun x => r+V (H.symm x)
  have fx (t : ℝ) : f (H t) = r+V t := by simp [f]
  have cf : Continuous f := by unfold f; fun_prop
  have pf : Function.Periodic f (2*π) := by
    intro x
    obtain ⟨t,rfl⟩ := H.surjective x
    rw [← per,fx,fx,pv t]
  have bd (x : ℝ) : f x ∈ Icc 1 5 :=
    ⟨by unfold f; linarith [hf.1.1,(abs_le.mp (b (H.symm x))).1],
      by unfold f; linarith [hf.1.2,(abs_le.mp (b (H.symm x))).2]⟩
  have ang (t : ℝ) : (twistStep τ s E (H t,r+V t)).1 = H (t+shift τ s r) := by
    have a := (eq t).1
    simp only [twistStep,shift] at a ⊢
    linarith
  have zero : s^2*c = 0 := by
    apply hit.no_translation cf pf bd
    intro x
    obtain ⟨t,rfl⟩ := H.surjective x
    rw [fx,ang,fx]
    simp only [twistStep]
    linarith [(eq t).2]
  refine ⟨H,V,f,prop,cv,per,pv,cf,pf,bd,fx,fun t => Prod.ext (ang t) ?_⟩
  simp only [twistStep]
  linarith [(eq t).2]

theorem CircleSolution.rotation (sol : CircleSolution τ s r E) (hf : GoodFrequency τ s r)
    (hit : MeetsGraphs 1 5 (twistStep τ s E)) :
    ∃ (H : ℝ ≃ₜ ℝ) (V f : ℝ → ℝ), Continuous V ∧
      (∀ t, H (t+2*π) = H t + 2*π) ∧ Function.Periodic V (2*π) ∧
      Continuous f ∧ Function.Periodic f (2*π) ∧ (∀ α, f α ∈ Icc 1 5) ∧
      (∀ t, f (H t) = r+V t) ∧ ∀ t, twistStep τ s E (H t,r+V t) =
        (H (t+shift τ s r),r+V (t+shift τ s r)) := by
  obtain ⟨H,V,c,cv,per,pv,b,eq⟩ := sol
  have aux : CircleSolutionWith (fun _ _ => True) τ s r E :=
    ⟨H,V,c,trivial,cv,per,pv,b,eq⟩
  obtain ⟨G,U,f,_,rest⟩ := aux.rotation hf hit
  exact ⟨G,U,f,rest⟩

end PlasmaLean.Circular.Construction.Flow
