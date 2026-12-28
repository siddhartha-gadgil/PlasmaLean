/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonWitness

/-! # Rigidity from the common launch observations -/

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

theorem vanish {α : Fin 6 → ℝ}
    (pos : ∀ i, 0 ≤ α i) (law : ∀ i s, 0 < s → angle i s = α i / s^3)
    (tr : ∃ B ≥ 0, Multiplier.Translations r α B)
    (across : ∀ J : ℝ, L ≤ 2*J → ∃ κ ≥ 0, Rotate.Across c r J κ m f) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ x : Space,
      Packet.gap f (t,x) = 0 ∧ ∀ i, ∀ᵐ v, m i (t,x,v) = 0 := by
  obtain ⟨R,_,H₁,pH,ray⟩ := witness c r w p h wf fit input dom evolution α
  let J := |L|+1
  have lj : L < J := (le_abs_self L).trans_lt (lt_add_one _)
  have pj : 0 < J := by unfold J; positivity
  obtain ⟨κ,k,a⟩ := across J (by linarith)
  obtain ⟨B,b,q⟩ := tr
  refine a.vanish c r p pj lj wf k b q pos law ?_ pH ray
  intro i
  refine ⟨α i,(r.measurable i).comp measurable_norm,fun x _ hx => ?_⟩
  dsimp only
  rw [law i _ (norm_pos_iff.mpr hx)]
  exact ⟨div_nonneg (pos i) (by positivity),le_rfl⟩

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
