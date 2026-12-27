/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnContractLayer

/-! # Nominal D–T performance for a homogeneous core and pressure shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract
open scoped NNReal


open Bath.Burn.Bosch

/-- Witnesses that the state, temperature readings, instantaneous fuel counts,
thermal storage and electron mixture belong to a single calibrated kinetic cell. -/
def Nominal (q : ℝ) (l : Layer) : Prop :=
  ∃ T, ∃ ht : T ∈ Icc (15:ℝ) 15.01,
    let μ := (window_filter.cut ht).law
    let k := accepted window (rate accept 52002 (reduced D Tm)) D Tm T
    ∃ u v, Cell μ μ q 10 k u v (capped T) (capped T) (alphaMean D Tm T A N) l.x ∧
      l.temp = temperatures μ μ (capped T) (capped T) u v l.x ∧
      (∀ s ∈ I,
        (l.x s).fuel = (∫ z, u s z ∂μ)/2 ∧ (l.x s).fuel = (∫ z, v s z ∂μ)/2 ∧
        (l.x s).thermal = fuelEnergy μ (capped T) u s + fuelEnergy μ (capped T) v s +
          22.5*(l.x s).ash + (l.x s).WE ∧
        3 < (l.x s).C ∧ (l.x s).C < 27) ∧
      ∃ i ∈ Ioo (0:ℝ) 1, ∃ j ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo (0:ℝ) 1,
        ∃ w g, Electron.Realizes volume (energyAt electron) (Plasma.density electron i)
          (Plasma.density electron j) (Plasma.density electron r) l.x 10 w g

theorem exists_nominal {q : ℝ} (hq : q ∈ Icc 0.009 0.01) : ∃ l, Nominal q l := by
  obtain ⟨T,ht,u,v,x,c,_⟩ :=
    Bosch.pulse nominal_mass nominal_reduced accept_gate (c := 52002) (by norm_num)
      hq (S := 10) (by norm_num)
  obtain ⟨l,hx,temp⟩ := layer_of_cell c
  subst x
  refine ⟨l,T,ht,u,v,c,temp,?_,?_⟩
  · intro s hs
    have m := c.d.count c.source c.reaction hs
    have n := c.d.flip.count c.source (fun z hz => by
      rw [c.reaction z hz,Depletion.flip_rate]) hs
    refine ⟨?_,?_,?_,(l.pulse.bounds s hs).cooling⟩
    · rw [m, State.fuel]; ring
    · rw [n, State.fuel]; ring
    · rw [c.remaining hs, State.thermal]
  · obtain ⟨i,hi,j,hj,r,hr,_,_,_,e⟩ :=
      c.plasma_electrons (show 0 < electron by norm_num [electron])
    exact ⟨i,hi,j,hj,r,hr,e⟩

/-- The same core and shell histories work for every prescribed volume split
and every external cycle history satisfying the fixed wall limits. This is the
homogeneous comparison with externally supplied local sinks. Neither a spatial
transport realization nor feasibility of the wall and sinks follows here. -/
theorem homogeneous_performance :
    ∃ a b, Nominal 0.01 a ∧ Nominal 0.009 b ∧
      ∀ (g : Geometry) (p : Plant), p.Safe →
        FinitePulsePerformance (spec g) (history g p a b) := by
  obtain ⟨a,ha⟩ := exists_nominal (q:=0.01) (by norm_num)
  obtain ⟨b,hb⟩ := exists_nominal (q:=0.009) (by norm_num)
  exact ⟨a,b,ha,hb,fun g p => performance g p a b⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating
