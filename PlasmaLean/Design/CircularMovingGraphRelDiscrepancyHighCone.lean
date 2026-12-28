/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformSheetHigh
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformFlatHigh

/-! # Uniform cone tails for one extracted momentum sequence -/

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

namespace SheetRun

/-- Uniformity in the cone vertex is essential here. The same further
subsequence is used for all six species and all positive tolerances. -/
def High (τ L A : ℝ) (J : Set Space) (t : ℕ → ℝ)
    (G : Fin 6 → ℕ → Spacetime → Space → ℝ) (b : ℕ → Space) (z ι : ℕ → ℕ) : Prop :=
  ∀ i η, 0 < η → ∀ᶠ n in atTop, ∀ᵐ y ∂volume.restrict (J ×ˢ Icc 0 τ),
    (∫ w in ball y.1 y.2, ∫ p in closedBall (0:Space) L \ closedBall 0 A,
      |aligned t G b z i (ι n) (WithLp.toLp 2 (y.2-‖w-y.1‖,w)) p|) ≤ η

variable {τ L A R : ℝ} {I J : Set Space} {t : ℕ → ℝ}
    {G : Fin 6 → ℕ → Spacetime → Space → ℝ} {b : ℕ → Space} {z ι : ℕ → ℕ}

theorem High.restrict (h : High τ L A J t G b z ι) (sub : I ⊆ J) :
    High τ L A I t G b z ι := by
  intro i η p
  filter_upwards [h i η p] with n hn
  exact ae_mono (Measure.restrict_mono (prod_mono sub (Subset.refl _)) le_rfl) hn

theorem High.ball (h : High τ L A (closedBall 0 R) t G b z ι) :
    High τ L A (ball 0 R) t G b z ι :=
  h.restrict ball_subset_closedBall

theorem High.subsequence (h : High τ L A J t G b z ι) {σ : ℕ → ℕ} (a : StrictMono σ) :
    High τ L A J t G b z (ι ∘ σ) :=
  fun i η p => a.tendsto_atTop.eventually (h i η p)

theorem cone_ball (R τ : ℝ) (x : Space) (hx : x ∈ closedBall (0:Space) R) :
    closedBall x τ ⊆ closedBall (0:Space) (R+τ) := by
  intro y hy
  rw [mem_closedBall] at hx hy ⊢
  exact (dist_triangle y x 0).trans ((add_le_add hy hx).trans_eq (add_comm ..))

end SheetRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
