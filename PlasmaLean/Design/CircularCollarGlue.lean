/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCollarUnique

/-! # Gluing vacuum fields on an open cover by agreement on overlaps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

theorem glue {U : Plane → Set Space} {B : Plane → Space → Space}
    (vac : ∀ x, VacuumField (U x) (B x))
    (same : ∀ x y, EqOn (B x) (B y) (U x ∩ U y)) :
    ∃ V : Space → Space, VacuumField (⋃ x, U x) V ∧ ∀ x, EqOn V (B x) (U x) := by
  classical
  let V := fun p : Space => if h : ∃ x, p ∈ U x then B h.choose p else 0
  have eq (x) : EqOn V (B x) (U x) := by
    intro p hp
    have ex : ∃ y, p ∈ U y := ⟨x,hp⟩
    unfold V
    rw [dite_eq_left ex]
    exact same _ _ ⟨ex.choose_spec,hp⟩
  have near (x) (p : Space) (hp : p ∈ U x) : V =ᶠ[𝓝 p] B x :=
    ((vac x).isOpen.eventually_mem hp).mono fun _ hy => eq x hy
  refine ⟨V,⟨isOpen_iUnion (fun x => (vac x).isOpen),?_,?_,?_⟩,eq⟩
  · intro p hp
    obtain ⟨x,hx⟩ := mem_iUnion.mp hp
    have d := (vac x).contDiffOn.contDiffAt ((vac x).isOpen.mem_nhds hx)
    exact (d.congr_of_eventuallyEq (near x p hx)).contDiffWithinAt
  · intro p hp
    obtain ⟨x,hx⟩ := mem_iUnion.mp hp
    rw [fieldDiv,(near x p hx).fderiv_eq]
    exact (vac x).div_eq_zero _ hx
  · intro p hp
    obtain ⟨x,hx⟩ := mem_iUnion.mp hp
    rw [fieldCurl,(near x p hx).fderiv_eq]
    exact (vac x).curl_eq_zero _ hx

end Cauchy

end PlasmaLean.Circular.Construction.Flow
