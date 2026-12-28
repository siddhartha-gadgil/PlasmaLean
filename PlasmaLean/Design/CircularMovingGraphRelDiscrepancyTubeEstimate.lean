/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubeGradient

/-! # The annular comparison with all costs in the planar frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Rotate

open Column Column.Change Column.Sheet Wedge Wedge.Remove Planar
open Rel.Kernel Rel.Kernel.Local.Reaction Translate
open Discrepancy.Comparison (zone form adjointLimit Absolute)

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {ρ ε K J R C : ℝ} {D : Set Space} {ψ : ℝ × Space → ℝ}
    {W : Fin 6 → ℝ → ℝ} {φ : Weight} {f : Cone.Box}
    {U : Spacetime → Transport.Values} {M : Fin 6 → XP → ℝ}
    {m : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

variable (a : Tube c r D R K U M m f)
include a

theorem Tube.estimate (q : Packet.Discrepancy T L C m)
    (b : Wedge.Remove.Annular (ψ:=ψ) R ρ φ) (p : 0 < ρ) (j : 0 ≤ J)
    (h : Continuous ψ) (n : ∀ x, 0 ≤ ψ x)
    (top : ∀ t ≥ T, ∀ x, ψ (t,x) = 0)
    (off : ∀ t x, ψ (t,x) ≠ 0 → x ∈ D)
    (w : ∀ i, Variation.Weight ε (W i)) (pe : 0 < ε) (le : ε ≤ 1)
    (upper : ∀ i z, φ i z ≤ J * ψ (Wedge.Remove.location z) * W i ‖z.2.2‖)
    (g : ∀ i, Integrable (stage (planar r i) (diffusive (angle i)) (m i) 0 (Packet.kick e f m i)
      (φ i)) (Wedge.Remove.region T D)) :
    Packet.Estimate r f D m W R K J ψ φ := by
  have e₁ := a.envelope c r b p j h n top off w pe le upper
  obtain ⟨v,t⟩ := a.absolute e₁
  have d := a.adjoint c r q b e₁.localTest g
  have l := a.reaction c r q ψ W J
  intro tol pt η u
  obtain ⟨k,⟨i,x⟩,y⟩ := ((t tol pt).and (v.thin.eventually
    (gt_mem_nhds (lt_min pe u)))).exists
  obtain ⟨u₁,u₂⟩ := lt_min_iff.mp y
  have z := a.gradient c r h e₁ v k u₁.le i
  refine ⟨v.a k,v.window k,v.δ k,⟨v.positive k,u₂.le⟩,?_⟩
  rw [l] at x
  linarith only [x,d,z]

end Rotate

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
