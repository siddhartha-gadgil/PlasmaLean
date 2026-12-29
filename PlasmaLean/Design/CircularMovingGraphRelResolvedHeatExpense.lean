/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatMarked
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatCarriers

/-! # Storage and release necessary for the one-percent test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun
open scoped Interval

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi (fun i t => α i/t^3)} (r : Measurement d)

/-- Numerical lower limits for this full-volume accounting convention.
Extraction counts the controller once, excluding radiative cooling. -/
structure Expense (D : Set Space) (Δ : ℝ) : Prop where
  launch : 4.11*10^39 < Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z
  release : 6.73*10^40 <
    ∫ t in (0:ℝ)..10, mass univ (Operation.powers v.a.p b.P r.cells).release t
  stored : 1.21*10^40 < ∫ z, Distributed.gain D (controller v.a.p b.P r.cells) 10 z
  reserve : 1.21*10^40 < (∫ z, capacity D (provision b.P Δ) z) * Δ

theorem expense {T : Set Space} {δ : ℝ} (a : r.Bill T)
    (p : Production b y hi r.cells Λ B) (e : Pair.Ledger r δ)
    (s : Stored r D Δ) : Expense r D Δ := by
  obtain ⟨i,g⟩ := s.controller _ (Or.inl rfl)
  have j := Pair.stored_lower r s.isolated e i
  have k := Pair.stored_upper (t:=10) i g (by norm_num [Retain.I])
  have l := a.budget
  have t := (lt_div_iff₀ (show 0 < Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z by
    linarith only [l])).mp p.funded
  exact ⟨l,by linarith only [l,t],by linarith only [l,j],by linarith only [l,j,k]⟩

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
