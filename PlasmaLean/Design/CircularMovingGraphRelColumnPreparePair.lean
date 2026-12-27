/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPrepareFits

/-! # Common parameters for arbitrary neutral seed pairs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal
open Kernel.Local.Reaction Rel.Transfer

namespace Column

/-- Extend the clipping ceiling of a prescribed reaction without changing
its collision parameters. Both seeds and the empty column fit at this cap. -/
theorem pair_parameters {e : ℝ} (l r : Seed (charges e)) (par : Parameters) :
    ∃ (p : Parameters) (P : ℝ), p.c = par.c ∧ p.q = par.q ∧ par.A ≤ p.A ∧
      0 < p.A ∧ max 215000 Sensors.reach ≤ P ∧
      Fits l p.A P ∧ Fits r p.A P ∧ Fits (vacuumSeed (charges e)) p.A P := by
  obtain ⟨M,Q,m,_,a⟩ := Seed.limits l r {0} univ
  let p : Parameters := { par with A := max par.A M, hA := par.hA.trans (le_max_left _ _) }
  have h : M ≤ p.A := le_max_right _ _
  have f : Fits l p.A Q := by
    intro y
    have g := a (0,y)
    rw [Seed.eq_inner l r _ _ _ (mem_singleton _)] at g
    exact ⟨g.1.2.trans h,g.2⟩
  have g : Fits r p.A Q := by
    intro y
    obtain ⟨x,hx⟩ := exists_ne (0:Space)
    have j := a (x,y)
    rw [Seed.eq_outer l r _ _ _ ⟨mem_univ _,by simp [hx]⟩] at j
    exact ⟨j.1.2.trans h,j.2⟩
  exact ⟨p,max Q (max 215000 Sensors.reach),rfl,rfl,le_max_left _ _,m.trans_le h,
    le_max_right _ _,f.enlarge (le_max_left _ _),g.enlarge (le_max_left _ _),
    fits_vacuum _ p.hA _⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
