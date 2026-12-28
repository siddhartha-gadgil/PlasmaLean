/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationAgreement
public import PlasmaLean.Design.CircularMovingGraphRelEveryInitial

/-! # Regions untouched by either of the two pressure releases -/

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

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace CompleteRun

/-- The buffer is independent of the dilation, angular rates and momentum cap. -/
theorem same_side (q : b ∉ cthickening 13 (frontier A)) :
    ∀ w ∈ ball b 12, w ∈ A ↔ b ∈ A := by
  intro w hw
  exact Cuts.side q (by rw [dist_comm]; linarith [mem_ball.mp hw])

theorem shield (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : 0 < Λ) (a : b ∉ cthickening 13 (frontier (scaledInner v Λ)))
    (c : b ∉ cthickening 13 (frontier (scaledOuter v Λ))) :
    closedBall b 13 ⊆ Dilation.back Λ ⁻¹' away v := by
  intro w hw
  have j : dist b w ≤ 13 := by rw [dist_comm]; exact mem_closedBall.mp hw
  rw [mem_preimage,away,mem_compl_iff,← wall.first,← wall.last]
  rintro (h|h)
  · apply a
    refine mem_cthickening_of_dist_le b w _ _ ?_ j
    rw [scaledInner,Cuts.frontier_scale pl,mem_preimage,← wall.inner]
    exact surface_sub _ wall.ref.oi Ψ h
  · apply c
    refine mem_cthickening_of_dist_le b w _ _ ?_ j
    rw [scaledOuter,Cuts.frontier_scale pl,mem_preimage,← wall.outer]
    exact surface_sub _ wall.ref.oo Ψ h

theorem patch_cover {D : Set Space} {q : Space → Prop}
    (localize : ∀ b ∈ D, ∀ᵐ w ∂volume.restrict (ball b 1), q w) :
    ∀ᵐ w ∂volume, w ∈ D → q w := by
  let U := fun b : D => ball b.val 1
  obtain ⟨s,c,w⟩ := (isLindelof_iff_lindelofSpace.mpr
    (inferInstance : LindelofSpace D)).elim_countable_subcover U (fun _ => isOpen_ball)
      (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self zero_lt_one⟩)
  have : Countable s := c.to_subtype
  have e (u : s) : ∀ᵐ y ∂volume, y ∈ U u.val → q y :=
    (ae_restrict_iff' measurableSet_ball).mp (localize u.val u.val.property)
  filter_upwards [ae_all_iff.mpr e] with x hx j
  obtain ⟨y,i,l⟩ := mem_iUnion₂.mp (w j)
  exact hx ⟨y,i⟩ l

theorem far_frontier (k : I ⊆ O) (q : b ∉ cthickening 13 O) :
    b ∉ cthickening 13 (frontier I) := by
  rw [← cthickening_closure] at q
  exact fun h => q (cthickening_subset_of_subset 13
    (frontier_subset_closure.trans (closure_mono k)) h)

end CompleteRun

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
