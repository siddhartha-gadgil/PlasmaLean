/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCommonPairs

/-! # A common signed light witness at a larger momentum radius -/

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

theorem witness (α : Fin 6 → ℝ) :
    ∃ R ≥ L, ∃ H ≥ 0, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Rays.Witness t R masses (charges e) angle α c
        (Packet.ordinary p) f (Packet.activeSingular p α) H := by
  obtain ⟨Q,src⟩ := source_rep r.solution.bounds d
  obtain ⟨G,law⟩ := cropped_law w d
  obtain ⟨R₁,h₁,y₁⟩ := src.support
  obtain ⟨R₂,_,y₂⟩ := law.support
  let R := max R₁ R₂
  have cap : L ≤ R := h₁.trans (le_max_left R₁ R₂)
  obtain ⟨K,pK,u⟩ := pairs c r w p h wf fit input dom evolution src law cap
    (fun i x y a => y₁ i x y fun q => a (closedBall_subset_closedBall (le_max_left ..) q))
    (fun i x y a => y₂ i x y fun q => a (closedBall_subset_closedBall (le_max_right ..) q))
  have q : Packet.Discrepancy T R C₀ m :=
    ⟨p.size,p.meas,p.bound, fun i y hy n =>
      ⟨(p.support i y hy n).1, (p.support i y hy n).2.trans cap⟩⟩
  exact ⟨R,cap,_,Rays.factor_pos R pK, Maxwell.witness_ae masses_pos (charges e) q pK u α⟩

end Common

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
