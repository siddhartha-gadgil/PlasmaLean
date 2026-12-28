/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetAbsolute

/-! # The exact initial inventory at every positive cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Net

variable {A O B E : Set Space} {U : ℝ → Set Space} (n : Nested A O E B U)
    {u : ℝ}

/-- The design count includes an initially empty region outside the plasma.
Clipping the label at the outer pressure face removes exactly this excess. -/
def occupiedCount (n : Nested A O E B U) (u : ℝ) :=
  n.geometry.count (min u (occupied O E))

include n in
theorem occupied_mem (hu : u ∈ Ioc (0:ℝ) 1) :
    min u (occupied O E) ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min hu.1 (n.geometry.inner.trans n.occupied_mem.1),(min_le_left ..).trans hu.2⟩

theorem occupied_pos (hu : u ∈ Ioc (0:ℝ) 1) : 0 < occupiedCount n u :=
  design_count_pos _ (occupied_mem n hu)

theorem occupied_le (u : ℝ) : occupiedCount n u ≤ n.geometry.count u := by
  have p := n.geometry.pos
  have q : min u (occupied O E) ≤ u := min_le_left _ _
  unfold occupiedCount Geometry.count Geometry.core Geometry.shell
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min q le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub q le_rfl) le_rfl) (by positivity))

theorem occupied_large (hu : u ∈ Ioc (0:ℝ) 1)
    (large : volume.real A / 2 ≤ u * volume.real E) :
    10^20*(volume.real A / 2) ≤ occupiedCount n u := by
  unfold occupiedCount
  rcases le_total u (occupied O E) with h|h
  · rw [min_eq_left h]
    exact n.large_count (Ioc_subset_Icc_self hu) large
  rw [min_eq_right h]
  exact n.at_occupied

theorem inventory (hu : u ∈ Ioc (0:ℝ) 1) (i : PulseSpecies) {g : Signals}
    (e : g.count i 0 =ᵐ[volume.restrict (U u)]
      O.indicator (nominal A (launchShare i) (launchShare i))) :
    mass (U u) (g.count i) 0 = launchShare i * occupiedCount n u := by
  have h : U (occupied O E) = O := n.second
  have hi := Ioc_subset_Icc_self hu
  have eq : U u ∩ O = U (min u (occupied O E)) := by
    rcases le_total u (occupied O E) with a|a
    · rw [min_eq_left a, inter_eq_self_of_subset_left ((n.mono hi n.occupied_cut a).trans h.subset)]
    rw [min_eq_right a,inter_eq_self_of_subset_right (h.symm.subset.trans
      (n.mono n.occupied_cut hi a)),h]
  rw [Cuts.mass,integral_congr_ae e,setIntegral_indicator n.reg_O.op.measurableSet,eq,
    n.nominal_integral (Ioc_subset_Icc_self (occupied_mem n hu)),occupiedCount,Geometry.count]
  ring

theorem stock (hu : u ∈ Ioc (0:ℝ) 1) {g : Signals}
    (e : ∀ i, g.count i 0 =ᵐ[volume.restrict (U u)]
      O.indicator (nominal A (launchShare i) (launchShare i))) :
    let N := mass (U u) (g.count .electron) 0
    0 < N ∧ N ≤ n.geometry.count u ∧
    mass (U u) (g.count .deuterium) 0 = N/2 ∧ mass (U u) (g.count .tritium) 0 = N/2 := by
  dsimp only
  rw [inventory n hu _ (e _),inventory n hu .deuterium (e _),inventory n hu .tritium (e _)]
  simp only [launchShare,one_mul]
  exact ⟨occupied_pos n hu,occupied_le n _,by ring,by ring⟩

end Net

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
