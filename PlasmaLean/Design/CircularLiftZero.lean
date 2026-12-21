/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftUpdate


/-! # Vanishing transport corrections at an exact solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
theorem coeff2_of_zero_trace {f : Angular} (h : ∀ x y : ℝ, f (x,y) = 0) (k : Mode) :
    coeff2 f k = 0 := by
  simp [coeff2,row,coeff1,h]

theorem primitive_of_zero_trace {f : Angular} (h : ∀ x y : ℝ, f (x,y) = 0) (ω : ℝ) :
    primitive ω f = 0 := by
  funext z
  simp [primitive,series,invert,coeff2_of_zero_trace h]

theorem stationary {b : Sources} {ω s : ℝ} (hs : 0 < s)
    (he : ∀ z ∈ strip s, b.E z = 0) (ht : ∀ z ∈ strip s, b.T z = 0) :
    b.v ω = 0 ∧ b.beta ω = 0 ∧ b.kappa ω = 0 ∧ b.xi ω = 0 := by
  have mem (x y : ℝ) : ((x:ℂ),(y:ℂ)) ∈ strip s := by simp [strip,hs]
  have e : mean b.E = 0 := coeff2_of_zero_trace (fun x y => he _ (mem x y)) 0
  have v : b.v ω = 0 := by
    apply primitive_of_zero_trace
    intro x y
    simp [Sources.first,e,he _ (mem x y)]
  have raw (x y : ℝ) : b.raw ω (x,y) = 0 := by
    simp [Sources.raw,Sources.va,v,ht _ (mem x y)]
  have beta : b.beta ω = 0 := by
    simp [Sources.beta,mean,coeff2_of_zero_trace raw]
  refine ⟨v,beta,by simp [Sources.kappa,e,beta],?_⟩
  apply primitive_of_zero_trace
  intro x y
  simp [Sources.second,beta,raw]

end PlasmaLean.Circular.CoilControl.Newton
