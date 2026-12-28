/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxHistory

/-! # A boundary layer estimate for a translated cut -/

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


namespace Grey


open Bath

namespace Aperture

variable {D : Set Space} {C l : ℝ} {w : Space}

/-- Both sides of the boundary are counted. -/
def LayerBound (D : Set Space) (C : ℝ) :=
  ∀ t ∈ Ioc (0:ℝ) 1, volume (thickening t (frontier D)) ≤ ENNReal.ofReal (C*t)

theorem near_edge {x y : Space} (i : x ∈ D) (o : y ∉ D) (h : dist x y < l) :
    x ∈ thickening l (frontier D) := by
  have ne : D ≠ univ := fun e => o (e.symm.subset (mem_univ _))
  obtain ⟨z,hz,e⟩ := exists_mem_frontier_infDist_compl_eq_dist i ne
  exact mem_thickening_iff.mpr ⟨z,hz,e.symm.le.trans_lt
    ((infDist_le_dist_of_mem (show y ∈ Dᶜ from o)).trans_lt h)⟩

theorem near_strips (h : ‖w‖ < l) :
    shift D w \ D ⊆ thickening l (frontier D) ∧
    D \ shift D w ⊆ thickening l (frontier D) := by
  have e (z : Space) : dist z (z-w) < l := by simpa [dist_eq_norm] using h
  constructor
  · rintro z ⟨i,o⟩
    have j := near_edge (D:=Dᶜ) (x:=z) (y:=z-w) o (notMem_compl_iff.mpr i) (e z)
    rwa [frontier_compl] at j
  rintro z ⟨i,o⟩
  exact near_edge i o (e z)

theorem strip_size (pc : 0 < C) (k : LayerBound D C)
    (hl : l ∈ Ioc (0:ℝ) 1) (p : ‖w‖ < l) :
    volume.real (shift D w \ D) ≤ C*l ∧ volume.real (D \ shift D w) ≤ C*l := by
  have upper (A : Set Space) (s : A ⊆ thickening l (frontier D)) :
      volume.real A ≤ C*l := by
    have r := (measure_mono s).trans (k l hl)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top r).trans_eq
      (ENNReal.toReal_ofReal (mul_pos pc hl.1).le)
  exact ⟨upper _ (near_strips p).1,upper _ (near_strips p).2⟩

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
