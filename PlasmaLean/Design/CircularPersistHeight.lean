/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistDeck

/-! # The invariant section as a periodic graph over the lifted angle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem section_height (d : SectionWitness F R z ι) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Function.Periodic f (2*π) ∧ (∀ x, (x,f x) ∈ strip d) ∧
      range (fun x => d.chart.C (x,f x)) = range d.Z := by
  obtain ⟨τ,s,r,E,g,ins,_,_,im⟩ := lifted_graph d
  let f := fun x => r + g.V (g.H.symm x)
  have value (t : ℝ) : f (g.H t) = r + g.V t := by simp [f]
  have lift (t : ℝ) : (g.H t,f (g.H t)) = g.X t := by rw [value]; rfl
  refine ⟨f,continuous_const.add (g.bounds.1.2.continuous.comp g.H.symm.continuous),?_,?_,?_⟩
  · intro x
    obtain ⟨t,rfl⟩ := g.H.surjective x
    rw [← g.degree,value,value,g.periodic t]
  · intro x
    obtain ⟨t,rfl⟩ := g.H.surjective x
    rw [lift]
    exact ins t
  · rw [← im]
    apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      obtain ⟨t,rfl⟩ := g.H.surjective x
      exact ⟨t,congrArg d.chart.C (lift t).symm⟩
    · rintro _ ⟨t,rfl⟩
      exact ⟨g.H t,congrArg d.chart.C (lift t)⟩

end PlasmaLean.Circular.Construction.Flow.Persist
