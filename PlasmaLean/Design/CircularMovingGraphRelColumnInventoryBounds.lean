/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCellFuelPath
public import PlasmaLean.Design.CircularMovingGraphRelColumnThermalPaths
public import PlasmaLean.Design.CircularMovingGraphRelColumnDaughters
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryEvolution

/-! # Simultaneous compact bounds throughout the radial pulse -/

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

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- All six populations from a single calibrated trajectory. -/
def inventory : Inventory z := by
  intro i
  apply Classical.choice
  fin_cases i <;> constructor
  · exact deuteronPath z
  · exact tritonPath z
  · exact electronPath z
  · exact slowPath z
  · exact heliumPath (deuteronPath z) (tritonPath z)
  · exact neutronPath (deuteronPath z) (tritonPath z)

include z in
theorem density_nonneg : 0 ≤ N := by linarith only [z.density.1]

def plasmaSeed (e : ℝ) := initialSeed z e N (density_nonneg z)

variable {z}

open Pulse.Exterior

namespace Inventory

variable (p : Inventory z) {M P : ℝ}

structure Cover (M P : ℝ) : Prop where
  density : ∀ t ∈ Icc 0 10, ∀ y, value p.profile t y ∈ Icc 0 M
  support : ∀ t ∈ Icc 0 10, ∀ y, y.2 ∉ closedBall (0:Space) P → value p.profile t y = 0

theorem cover : ∃ M P, p.Cover M P := by
  choose m d using fun i => (p.compact i).exists_bound_of_continuous (p.smooth i).continuous
  obtain ⟨M,h⟩ := (finite_range m).bddAbove
  obtain ⟨K,k,w⟩ := p.bounded_support
  obtain ⟨P,u⟩ := (k.image continuous_snd).isBounded.subset_closedBall (0:Space)
  refine ⟨M,P,?_,?_⟩
  · intro s hs y
    exact ⟨mul_nonneg (density_nonneg z) ((p y.1).nonneg s hs y.2),
      (le_abs_self _).trans ((d y.1 (s,y.2)).trans (h (mem_range_self _)))⟩
  intro s _ y hy
  exact w s y (fun j => hy (u ⟨y,j,rfl⟩))

theorem Cover.enlarge {M' P' : ℝ} (h : p.Cover M P) (d : M ≤ M') (k : P ≤ P') :
    p.Cover M' P' where
  density t ht y := ⟨(h.density t ht y).1,(h.density t ht y).2.trans d⟩
  support t ht y hy := h.support t ht y (mt (fun u => closedBall_subset_closedBall k u) hy)

theorem origin (e : ℝ) : p.cell 0 = seedCell (plasmaSeed z e) :=
  p.initial e (density_nonneg z)

theorem Cover.fits (h : p.Cover M P) (e : ℝ) : Fits (plasmaSeed z e) M P := by
  have c : Continuous (value p.profile 0) := p.joint.comp (continuous_const.prodMk continuous_id)
  have j := p.cell_ae 0
  rw [p.origin e] at j
  have a := Measure.eq_of_ae_eq ((seedCell_ae _).symm.trans j) (plasmaSeed z e).cont c
  intro y
  rw [a]
  exact ⟨(h.density 0 (by simp) y).2,h.support 0 (by simp) y⟩

end Inventory

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
