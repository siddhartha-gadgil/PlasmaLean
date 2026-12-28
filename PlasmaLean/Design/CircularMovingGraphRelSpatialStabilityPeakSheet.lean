/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakScreen

/-! # Resolving translated histories whose centers see a sheet -/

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

variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C S : ℝ} {I O : Set Space} {y₀ w : Space} {c₀ : Coordinates}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots} {α : Fin 6 → ℝ}

variable {pN : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L (Sensors.radial _ pN F hi)
      (Λ n) (k n) h (δ n) (amp n)}
    {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}


namespace Stability.Peak

open SheetRun Pulse.Retarded.Timelike

variable {U₀ Y₀ : ℝ} {d : Space}


theorem sheet_limit (c₀ : Coordinates) (u : Realization τ e M P' D Z L a.p P rate B l₀ r₀)
    (f : Column.Fits l₀ M P') (j : Column.Fits r₀ M P')
    (off : ∀ x, ‖B x - d‖ ≤ U₀) (length : τ ≤ 10) {K' : ℝ}
    (price : referenceCap e M P' U₀ 10 P ≤ K') :
    FrameLimit τ K' (fieldPrice e M P' U₀ P) (sheetFrame c₀ u) (c₀.phase u) := by
  refine ⟨sheet_int c₀ u,?_,?_,ae_of_all _ (fun z i => c₀.phase_cell u z i)⟩
  · filter_upwards [ae_restrict_mem (screen_meas τ)] with z h
    simp only [sheetFrame,Coordinates.vector,LinearIsometryEquiv.norm_map]
    exact step_field u f j off length _ (Ioo_subset_Icc_self h.1) _
  have sub : screen τ ⊆ Pulse.slab τ := fun _ h => h.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (ae_all_iff.mpr (Coordinates.centered_phase u f j off c₀ length))] with z h
  let U := (sheetFrame c₀ u z).2.2
  have b : MeasurableSet {p : Species.Momentum | p.2 ∉ closedBall 0 K' → U p = 0} := by
    simp only [imp_iff_not_or,not_not]
    exact (measurableSet_closedBall.preimage measurable_snd).union
      (measurableSet_eq_fun (Lp.stronglyMeasurable U).measurable measurable_const)
  rw [Measure.ae_prod_iff_ae_ae b,Measure.ae_count_iff]
  intro i
  filter_upwards [h i,c₀.phase_cell u z i] with p g b d
  exact b.symm.trans (g (price.trans_lt (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr d))))

abbrev sees (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s
    (Λ n) (k n) h (δ n) (amp n)) (b : ℕ → Space) (τ A β : ℝ) :=
  Cluster (fun n => E (k n) (r n).pos.le (prefixHistory (r n).le (r n).u))
    (fun n => Species.B (k n) (r n).pos.le (r n).D (prefixHistory (r n).le (r n).u))
    (fun n => (r n).f) b τ A β

theorem sheet_cluster (a : SheetRun.Bulk r c₀ u G b z ι)
    (sample : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L C b
      (Sensors.radial _ pN F hi) P G z g)
    (mono : StrictMono ι) (time : τ < S)
    (f : Column.Fits l₀ M P') (j : Column.Fits r₀ M P')
    (off : ∀ x, ‖B x - d‖ ≤ U₀) (length : τ ≤ 10) {K' : ℝ}
    (price : referenceCap e M P' U₀ 10 P ≤ K') (l : K' ≤ L)
    (width : ∀ x ∈ canvas τ, |c₀.axial x|+τ ≤ Z) :
    sees r b τ K' (fieldPrice e M P' U₀ P) := by
  have v := sheet_limit c₀ u f j off length price
  have t := a _ (canvas_compact τ) width
  refine v.cluster sample l time mono _ _ ?_ ?_
  · exact t.1.comp mono.tendsto_atTop
  exact t.2

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
