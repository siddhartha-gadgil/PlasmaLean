/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistLaw
public import PlasmaLean.Design.CircularPersistInject
public import PlasmaLean.Design.CircularPersistDeck

/-! # Injectivity and local analytic inversion of the lifted return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} (d : SectionWitness F R z ι)


variable {B : Space → Space} {S : Set Plane} {σ c : ℝ}

theorem inject_lift (vac : VacuumField V B)
    (ok : ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q) :
    InjOn (lifted d (back B (2*π))) S := by
  intro x hx y hy e
  have eq : back B (2*π) (d.chart.C x) = back B (2*π) (d.chart.C y) :=
    (ok x hx).2.2.1.2.1.symm.trans ((congrArg d.chart.C e).trans (ok y hy).2.2.1.2.1)
  obtain ⟨k,hk⟩ := chart_deck d (ok x hx).2.1 (ok y hy).2.1
    (back_injective two_pi_pos.le vac (ok x hx).1 (ok y hy).1 eq)
  rw [hk,lifted_deck] at e
  exact hk.trans (by rw [add_left_cancel (e.trans (add_zero _).symm),add_zero])

theorem open_lift (vac : VacuumField V B) (op : IsOpen S)
    (ok : ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q) :
    IsOpen (lifted d (back B (2*π)) '' S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨g,a,h,k⟩ := inverse_chart (ok x hx).2.2.2.1 (area_law d vac op ok x hx).2.2.2.ne'
  have m := op.mem_nhds hx
  rw [← h.self_of_nhds] at m
  filter_upwards [k,a.continuousAt.tendsto.eventually m] with y e my
  exact ⟨g y,my,e⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
