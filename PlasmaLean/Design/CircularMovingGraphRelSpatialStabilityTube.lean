/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMargins

/-! # Uniform boundary constants for swept regular sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts GraphMetric.Dilation
variable {A O E B D S T U : Set Space} {L C K M t : ℝ}


/-- This part of regularity is also useful for non-open sets. -/
structure Tube (D : Set Space) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  layer : ∀ t ∈ Ioc (0:ℝ) 1, volume (thickening t (frontier D)) ≤ ENNReal.ofReal (C*t)

theorem tube_of_regular (h : Regular D) : ∃ C, Tube D C := by
  obtain ⟨C,p,k⟩ := h.layer
  exact ⟨C,p.le,k⟩

theorem Tube.mono (h : Tube D C) (e : C ≤ K) : Tube D K :=
  ⟨h.nonneg.trans e,fun t ht => (h.layer t ht).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right e ht.1.le))⟩

theorem Tube.combine (d : Tube D C) (e : Tube E K) (sub : frontier S ⊆ frontier D ∪ frontier E) :
    Tube S (C+K) := by
  refine ⟨add_nonneg d.nonneg e.nonneg,?_⟩
  intro t ht
  have s : thickening t (frontier S) ⊆ thickening t (frontier D ∪ frontier E) := by
    intro y hy
    obtain ⟨x,hx,k⟩ := mem_thickening_iff.mp hy
    exact mem_thickening_iff.mpr ⟨x,sub hx,k⟩
  rw [thickening_union] at s
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg d.nonneg ht.1.le) (mul_nonneg e.nonneg ht.1.le)]
  exact (measure_mono s).trans ((measure_union_le _ _).trans
    (add_le_add (d.layer t ht) (e.layer t ht)))

theorem Tube.union (d : Tube D C) (e : Tube E K) : Tube (D ∪ E) (C+K) :=
  d.combine e ((frontier_union_subset D E).trans (union_subset_union inter_subset_left inter_subset_right))

theorem Tube.inter (d : Tube D C) (e : Tube E K) : Tube (D ∩ E) (C+K) :=
  d.combine e ((frontier_inter_subset D E).trans (union_subset_union inter_subset_left inter_subset_right))

theorem Tube.diff (d : Tube D C) (e : Tube E K) : Tube (D \ E) (C+K) :=
  d.inter (show Tube Eᶜ K from ⟨e.nonneg,by rw [frontier_compl]; exact e.layer⟩)

open Real in
theorem tube_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    Tube (ball x r) (6*(r+1)^2*(π*4/3)) := by
  refine ⟨by positivity,?_⟩
  intro t ht
  have pt := ht.1
  let a := max 0 (r-t)
  have ha : 0 ≤ a := le_max_left _ _
  have ll : a ≤ r+t := max_le (by positivity) (by linarith)
  have sub : thickening t (frontier (ball x r)) ⊆ ball x (r+t) \ ball x a := by
    intro y hy
    obtain ⟨z,hz,dy⟩ := mem_thickening_iff.mp hy
    have h : dist z x = r := mem_sphere.mp (frontier_ball_subset_sphere hz)
    refine ⟨mem_ball.mpr (by linarith [dist_triangle y z x]),?_⟩
    exact not_lt.mpr (max_le dist_nonneg (by linarith [dist_triangle z y x,dist_comm z y]))
  apply (measure_mono sub).trans
  rw [measure_sdiff (ball_subset_ball ll) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne,EuclideanSpace.volume_ball_fin_three,
    EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow (add_nonneg hr pt.le),
    ← ENNReal.ofReal_pow ha,← ENNReal.ofReal_mul (by positivity : 0 ≤ (r+t)^3),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ a^3),
    ← ENNReal.ofReal_sub _ (by positivity : 0 ≤ a^3 * (π*4/3))]
  apply ENNReal.ofReal_le_ofReal
  have tt := ht.2
  have da : r+t-a ≤ 2*t := by linarith [show r-t ≤ a from le_max_right _ _]
  have la : a ≤ r+1 := by linarith
  have lt : r+t ≤ r+1 := by linarith
  calc
    _ = (r+t-a)*((r+t)^2+(r+t)*a+a^2)*(π*4/3) := by ring
    _ ≤ 2*t*((r+1)^2+(r+1)*(r+1)+(r+1)^2)*(π*4/3) := by gcongr
    _ = _ := by ring



theorem Tube.sweep {R : ℝ} (d : Tube D C) (e : Tube E K)
    (h : Cuts.Sweep D E S) (sub : E ⊆ ball (0:Space) R) (p : 0 ≤ R) :
    Tube S (C+(K+6*(R+1)^2*(Real.pi*4/3))) := by
  obtain ⟨r,pr,rfl⟩ := h
  have g : E ∩ ball (0:Space) r = E ∩ ball 0 (min r R) :=
    by
      ext z
      simp only [mem_inter_iff,mem_ball,lt_min_iff]
      exact ⟨fun h => ⟨h.1,h.2,mem_ball.mp (sub h.1)⟩,fun h => ⟨h.1,h.2.1⟩⟩
  rw [g]
  apply d.union
  apply e.inter
  refine (tube_ball 0 (le_min pr p)).mono ?_
  have a : 0 ≤ min r R := le_min pr p
  gcongr
  exact min_le_right ..

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
