/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeReturn
public import PlasmaLean.Design.CircularTubeLaw

/-! # Existence of periodic analytic extensions with the complex density law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {τ s r : ℝ} {E : Plane → Plane} {g : InvariantGraph τ s r E}
  {P : Angles → Angles} {q : Angles → ℂ}

theorem extension_exists (g : InvariantGraph τ s r E) (input : CircleInput τ s r E)
    (D : PreservedDensity (twistStep τ s E)) :
    ∃ P q, Extension g P q := by
  obtain ⟨P,ret,agree,ap⟩ := return_extension input
  have per : Function.Periodic (fun x => (D.ρ x)⁻¹) ((2*π,0) : Plane) :=
    fun x => congrArg Inv.inv (D.periodic x)
  obtain ⟨q,den,real,localq⟩ := scalar_extension _ per
  have aq (x : Plane) (hx : x ∈ actionStrip) : AnalyticAt ℂ q (embedPoint x) :=
    localq x ((D.analytic x hx).inv (D.positive x hx).ne')
  have act (t : ℝ) : g.X t ∈ actionStrip := ⟨trivial,g.interior input.2.2.1 t⟩
  refine ⟨P,q,fun x _ => agree x,?_,ret,den,fun t => ap _ (act t),fun t => aq _ (act t),?_⟩
  · intro x hx
    rw [real]
    exact ⟨inv_pos.mpr (D.positive x ⟨trivial,hx⟩),rfl⟩
  · intro t
    apply complex_transport input D agree real ap aq _ (act t)
    have eq : twistStep τ s E (g.X t) = g.X (t+shift τ s r) := g.equation t
    rw [eq]
    exact act _

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
