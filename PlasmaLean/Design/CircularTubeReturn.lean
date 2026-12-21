/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeScalar


/-! # Complex extension of the twist map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open CircleEquation

open Filter Topology

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control

theorem return_extension {τ s r : ℝ} {E : Plane → Plane}
    (input : CircleInput τ s r E) :
    ∃ P : Angles → Angles,
      (∀ a, P (a+((2*π,0):Angles)) = P a + ((2*π,0):Angles)) ∧
      (∀ x : Plane, P (embedPoint x) = embedPoint (twistStep τ s E x)) ∧
      ∀ x ∈ actionStrip, AnalyticAt ℂ P (embedPoint x) := by
  have pe : Function.Periodic E ((2*π,0):Plane) := by
    intro x
    obtain ⟨u,v⟩ := x
    simpa [Prod.mk_add_mk] using input.2.2.2.1.1 (u,v)
  obtain ⟨f,pf,ef,af⟩ := scalar_extension (fun x => (E x).1) (fun x => congrArg Prod.fst (pe x))
  obtain ⟨g,pg,eg,ag⟩ := scalar_extension (fun x => (E x).2) (fun x => congrArg Prod.snd (pe x))
  refine ⟨fun z => (z.1 + (omega:ℂ)*(2*π) + (s:ℂ)^2 * (τ*z.2 + f z),
    z.2 + (s:ℂ)^2 * g z),?_,?_,?_⟩
  · intro z
    simp only [pf z,pg z,Prod.ext_iff,Prod.fst_add,Prod.snd_add,add_zero]
    exact ⟨by ring,trivial⟩
  · intro x
    simp only [ef x,eg x]
    simp [embedPoint,twistStep]
  · intro x hx
    have a := input.2.2.2.2.2.1 x hx
    have u := af x (analyticAt_fst.comp a)
    have v := ag x (analyticAt_snd.comp a)
    exact ((analyticAt_fst.add analyticAt_const).add
      (analyticAt_const.mul ((analyticAt_const.mul analyticAt_snd).add u))).prod
        (analyticAt_snd.add (analyticAt_const.mul v))

end PlasmaLean.Circular.Construction.Flow.RotationSeries
