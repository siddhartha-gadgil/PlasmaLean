/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneTime

/-! # Every homogeneous fuel inventory remains below launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}

open Kernel.Local.Reaction Pulse.Exterior

namespace Inventory

variable (p : Inventory z)

variable {P : Parameters} {s : Transfer.Sensors}

open Rel.Transfer (Sensors)
variable {A N₀ R : ℝ} {pa : 0 ≤ A}

theorem net_fuel (P : Parameters) (u : Cell) {i : Fin 6} (f : i ∈ fuels) (x : Space) :
    net P u (i,x) ≤ 0 := by
  rcases f with rfl|rfl
  · exact (net_slots P u x).1.trans_le (neg_nonpos.mpr ENNReal.toReal_nonneg)
  exact (net_slots P u x).2.1.trans_le (neg_nonpos.mpr ENNReal.toReal_nonneg)

theorem fuel_bound (ht : t ∈ Icc 0 10) (y : Species.Momentum) (f : y.1 ∈ fuels) :
    value p.profile t y ≤ value p.profile 0 y := by
  obtain ⟨M,_,b⟩ := p.cover
  have m : 0 ≤ M := (b.density t ht y).1.trans (b.density t ht y).2
  let P := commonParameters z.fit m
  suffices h : ∀ s ∈ Ioo (0:ℝ) 10, dt p.profile s y ≤ 0 by
    simpa only [zero_mul,add_zero] using p.upper_by_slope ht h
  intro u hu
  have j : Ceiling fuels P.A (p.cell u) := by
    filter_upwards [p.cell_ae u] with k e _
    rw [e]
    exact b.density u (Ioo_subset_Icc_self hu) k
  obtain ⟨s,c⟩ := p.current_law rfl rfl hu j
  apply p.slope_bound isOpen_univ _ (mem_univ y.2)
  filter_upwards [species_ae c y.1,
    species_ae (s.gain_upper a.p P u (le_refl Sensors.reach) (p.cell u)) y.1] with x l g _
  rw [l]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ((s.theta a.p).bound u _).1
    (net_fuel P _ f x)) (g.2 (Or.inl f))

theorem fuel_cap (h : ∀ y, value p.profile 0 y ≤ A) (ht : t ∈ Icc 0 10) :
    Ceiling fuels A (p.cell t) := by
  filter_upwards [p.cell_ae t] with y e f
  rw [e]
  exact ⟨mul_nonneg (density_nonneg z) ((p y.1).nonneg t ht y.2),
    (p.fuel_bound ht y f).trans (h y)⟩

end Inventory
end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
