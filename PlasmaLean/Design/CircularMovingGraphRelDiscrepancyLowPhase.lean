/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLowLine
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointSolution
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

variable
    {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}


theorem low_line (length : T ≤ 10) (i : Fin 6) :
    ∀ᵐ y ∂Planar.slab T, ∀ᵐ p : Space, referenceCap e M P D 10 par < ‖p‖ →
      cellsOf L (linePhase r.b r.g) y (i,p) = 0 := by
  apply r.symm.transfer r.sample.bound
    (p:=fun _ u => ∀ᵐ p : Space, referenceCap e M P D 10 par < ‖p‖ → u (i,p) = 0)
  · intro _ _
    exact (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i).mono fun _ h _ => h
  filter_upwards [low_run r length i,slab_cartesian r.sample.observations.limit] with x h b _
  filter_upwards [species_ae b.cell i,(ae_restrict_iff' measurableSet_closedBall).mp h]
    with p j eq large
  rw [show cellsOf L r.g (WithLp.toLp 2 x) (i,p) = _ from j]
  by_cases hp : p ∈ closedBall (0:Space) L
  · simp [crop,allSlots,hp,eq hp large]
  simp [crop,allSlots,hp]

variable (c : Coordinates)
theorem low_slab (length : T ≤ 10) (i : Fin 6) :
    ∀ᵐ x ∂volume.restrict (Pulse.slab T), ∀ᵐ p : Space,
      referenceCap e M P D 10 par < ‖p‖ → c.phase r i x p = 0 := by
  filter_upwards [c.normal_ae (low_line r length i)] with x hx
  filter_upwards [c.slot_ae r x i,rotate_slot c.O (cellsOf L (linePhase r.b r.g)
    (c.normalPoint x)) i,c.O.measurePreserving.quasiMeasurePreserving.ae hx] with p e a h hp
  rw [e,a]
  exact h (by rwa [c.O.norm_map])

theorem low_section (length : T ≤ 10) (i : Fin 6) (X : Set Space) :
    ∀ᵐ x ∂volume.restrict (Pulse.Discrepancy.sectionSet T X),
      ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      referenceCap e M P D 10 par < ‖p‖ → c.phase r i x p = 0 := by
  have sub : Pulse.Discrepancy.sectionSet T X ⊆ Pulse.slab T := fun _ h => h.1
  filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) (c.low_slab r length i)] with x hx
  exact ae_restrict_of_ae hx

theorem low_phase (length : T ≤ 10) (i : Fin 6) :
    ∀ᵐ y ∂Pulse.Discrepancy.phase T L, referenceCap e M P D 10 par < ‖y.2‖ →
      c.phase r i y.1 y.2 = 0 := by
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · filter_upwards [c.low_slab r length i] with x hx
    exact ae_restrict_of_ae hx
  simp only [imp_iff_not_or]
  exact (measurableSet_lt measurable_const measurable_snd.norm).compl.union
    (measurableSet_eq_fun (c.limit_box r i).1 measurable_const)

end Coordinates
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
