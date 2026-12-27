/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCells

/-! # Lifting physical cells into oriented coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer Flight Flight.Species
open scoped ENNReal
open scoped RealInnerProductSpace ContDiff
open Average (Spacetime)
open Change
namespace Coordinates

variable (c : Coordinates)
    {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}


theorem phase_cell (x : Spacetime) (i : Fin 6) :
    c.phase r i x =ᵐ[volume] Change.Comparison.slot (cellsOf L (c.phase r) x) i := by
  rw [c.cells r x]
  exact c.slot_ae r x i

theorem phase_meas (σ : Measure Spacetime) :
    AEStronglyMeasurable (cellsOf L (c.phase r)) σ :=
  RegionalLimit.of_joint (f:=c.phase r) (fun i => (c.limit_box r i).1)
    (fun i => Eventually.of_forall fun x => (c.phase_cell r x i).symm)

theorem source_cap (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∃ N ≥ 0, ∀ i x p, ‖c.source Q i x p‖ ≤ N := by
  obtain ⟨N,h,b⟩ := src.bound
  exact ⟨N,h,fun i x p => b i (c.normalPoint x) (c.O p)⟩

theorem source_off (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∃ R ≥ L, ∀ i x p, p ∉ closedBall (0:Space) R → c.source Q i x p = 0 := by
  obtain ⟨R,h,b⟩ := src.support
  refine ⟨R,h,fun i x p l => b i (c.normalPoint x) (c.O p) ?_⟩
  simpa only [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map] using l

/-- The exceptional set in the lifted M21 estimate is independent of the
weights, the comparison cell, and the representatives used for that cell. -/
theorem comparison (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂volume.restrict (Pulse.slab T),
      ∀ {ε : ℝ} {V : Fin 6 → ℝ → ℝ} {u : Cell} {G Z' : Fin 6 → Space → ℝ},
      (∀ i, Variation.Weight ε (V i)) → 0 < ε → ε ≤ 1 →
      Kinetic.Packed par r.C L u →
      (∀ i, G i =ᵐ[volume] Comparison.slot u i) →
      (∀ i, Z' i =ᵐ[volume] Comparison.output d par u i) →
      Comparison.gap V (fun i => c.source Q i x) Z' ≤
        K * Comparison.gap V (fun i => c.phase r i x) G := by
  have y := (c.limit_box r 0).2 0 0
  obtain ⟨K,p,h⟩ := Comparison.representatives par d r.C L (y.1.trans y.2)
  refine ⟨K,p,?_⟩
  filter_upwards [c.packed_ae r,c.source_ae r src] with x k a
  intro ε V u G Z' w q l m g f
  exact h w q l k m (c.phase_cell r x) g a f


theorem larger {C W C' W' : ℝ} {u : Cell} (k : Kinetic.Packed par C W u)
    (b : C ≤ C') (l : W ≤ W') : Kinetic.Packed par C' W' u := by
  refine ⟨k.nonneg.trans b,k.box.mono b,k.fuel,?_⟩
  exact k.support.mono fun _ h q => h fun y => q (closedBall_subset_closedBall l y)

/-- Allow the second solution to have unrelated amplitude and support bounds. -/
theorem comparison_any (C W : ℝ) (src : SourceRep T L d par (linePhase r.b r.g) Q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂volume.restrict (Pulse.slab T),
      ∀ {ε : ℝ} {V : Fin 6 → ℝ → ℝ} {u : Cell} {G Z' : Fin 6 → Space → ℝ},
      (∀ i, Variation.Weight ε (V i)) → 0 < ε → ε ≤ 1 →
      Kinetic.Packed par C W u →
      (∀ i, G i =ᵐ[volume] Comparison.slot u i) →
      (∀ i, Z' i =ᵐ[volume] Comparison.output d par u i) →
      Comparison.gap V (fun i => c.source Q i x) Z' ≤
        K * Comparison.gap V (fun i => c.phase r i x) G := by
  have y := (c.limit_box r 0).2 0 0
  obtain ⟨K,p,h⟩ := Comparison.representatives par d (max r.C C) (max L W)
    ((y.1.trans y.2).trans (le_max_left _ _))
  refine ⟨K,p,?_⟩
  filter_upwards [c.packed_ae r,c.source_ae r src] with x k a
  intro ε V u G Z' w q l m g f
  exact h w q l (larger k (le_max_left _ _) (le_max_left _ _))
    (larger m (le_max_right _ _) (le_max_right _ _)) (c.phase_cell r x) g a f

end Coordinates
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
