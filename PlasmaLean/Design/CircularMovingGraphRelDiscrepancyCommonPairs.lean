/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonInput

/-! # Producing the signed light identities on the observed family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Common
open Column Column.Sheet Column.Change.Wedge Rotate Rel.Kernel.Local.Reaction
open Transport

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e M P D Z L d par angle H l r₀)
    {S B t C R ρ : ℝ} {U : Spacetime → Values} {A : Set Space}
    {g W : SpaceSlots} {b : Space} {m : Fin 6 → Remove.Domain → ℝ} {f : Cone.Box}
    {Y : Space → MaxwellGroup.Fiber} {H₀ : Space → Space}

open Rel.Transfer Column.Change
variable {V : ℕ → Spacetime → Values} {Q : LineSlots} {G : SpaceSlots}
    {τ : ℕ → ℝ} {v : ℕ → ℝ → Total} {a : ℕ → Space} {s : Sensors}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {I : Species.Phase → ℝ} {K C₀ : ℝ}


variable (w : Sample τ v S L C a s par F z g)
    (p : Packet.Discrepancy T L C₀ m) (h : Family c r g W Y H₀ B V)
    (wf : f.Wedge T) (fit : Consistent c r g W Y H₀ B V m f)
    (input : Input c r S s g I Y H₀)
    (dom : ∀ i, ∀ᵐ y ∂Discrepancy.phase S L, |g i y.1 y.2 - c.phase r i y.1 y.2| ≤ W i y.1 y.2)
    (evolution : Equations T L e g Y H₀)

include w p h wf fit input dom evolution

theorem pairs (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : Law S L s par d (cropped L g) G) (cap : L ≤ R)
    (planeOff : ∀ i x p, p ∉ closedBall (0:Space) R → Q i x p = 0)
    (off : ∀ i y p, p ∉ closedBall (0:Space) R → G i y p = 0) :
    ∃ K ≥ 0, ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Maxwell.Pair t R masses (charges e) angle c m f K n := by
  obtain ⟨K,hK,pair⟩ := shield_pair c r w src law dom B
  refine ⟨K,hK,?_⟩
  intro n
  let A := closedBall (0:Space) (n+T)
  have k : IsCompact A := isCompact_closedBall _ _
  have z : A ⊆ ball (0:Space) (n+T+1) := closedBall_subset_ball (lt_add_one _)
  obtain ⟨U,q⟩ := h 0 (n+T+1)
  have l := fit _ _ _ q
  have inner : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [inner,evolution k z cap q.meas q.finite q.field,l.last c r wf]
    with t ht ev term
  obtain ⟨iu,bd⟩ := q.restrict c r ht.2.le z
  have d := l.smaller c r ht.2.le z
  refine pair (ht.2.trans input.time).le ht ht.2.le cap k p iu bd ?_ ?_
    (closedBall_subset_closedBall (by exact add_le_add_right ht.2.le _)) planeOff
    ?_ (ae_of_all _ fun _ _ => rfl) (input.initial.magnetic A) ev
    (input.tensor c r w law cap off q k z ht) ?_
  · exact d.field.mono fun _ a l => (a l.le).le
  · exact fun i => (d.phase i L).mono fun _ a l => (a l.le).le
  · filter_upwards [d.edge,ae_restrict_mem (section_meas t k.measurableSet)]
      with y a b g₁ g₂
    exact a (by linarith [b.1.2,ht.2]) g₂.le
  have sub : ball (0:Space) n ⊆ ball (0:Space) (n+T+1) :=
    ball_subset_ball (by linarith [r.pt])
  exact ae_mono (Measure.restrict_mono sub le_rfl) term

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
