/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatEnvelope

/-! # Controller and radiative channels on the measured profiles -/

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
    {d : BalancedPulse b W S₀ w Λ L F hi rate} {r : Measurement d}

theorem source (h : Envelope v Λ D r.cells) :
    Distributed.Source D (Distributed.ceiling b.P) (Distributed.cooling v.a.p b.P r.cells) := by
  have a := Operation.cells_of_traces b.box r.traces
  have m := Operation.removed_meter (P:=b.P) (L:=L) v.a.p a.nonneg
  refine ⟨h.compact,(m.power_bound a).meas,?_,?_⟩
  · intro t z
    have p : (0:ℝ) ≤ 10^20 * Fusion.keV := by norm_num [Fusion.keV]
    have j := m.bound _ (a.si.packed t z)
    exact ⟨mul_nonneg p j.1,mul_le_mul_of_nonneg_left j.2 p⟩
  intro t ht
  filter_upwards with z n
  have i : Operation.restore r.cells t z = 0 := h.vanish t ht z n
  rw [Distributed.cooling,Operation.power,i,m.vacuum,mul_zero]

theorem split_nonneg (r : Measurement d) (t : ℝ) (z : Space) :
    0 ≤ (Operation.powers v.a.p b.P r.cells).rad t z ∧
    0 ≤ controller v.a.p b.P r.cells t z := by
  have a := Operation.cells_of_traces b.box r.traces
  have p : (0:ℝ) ≤ 10^20 * Fusion.keV := by norm_num [Fusion.keV]
  have j := a.si.packed t z
  exact ⟨mul_nonneg p ((Operation.radiation_meter v.a.p a.nonneg).bound _ j).1,
    mul_nonneg p ((Operation.extracted_meter v.a.p a.nonneg).bound _ j).1⟩

theorem channels (h : Envelope v Λ D r.cells) :
    Distributed.Source D (Distributed.ceiling b.P) (Operation.powers v.a.p b.P r.cells).rad ∧
    Distributed.Source D (Distributed.ceiling b.P) (controller v.a.p b.P r.cells) := by
  have j := source h
  have a := Operation.cells_of_traces b.box r.traces
  have e (t z) : Distributed.cooling v.a.p b.P r.cells t z =
      (Operation.powers v.a.p b.P r.cells).rad t z + controller v.a.p b.P r.cells t z := by
    rw [cooling_split]
    rfl
  refine ⟨j.subchannel ((Operation.radiation_meter v.a.p a.nonneg).power_bound a).meas ?_,
    j.subchannel ((Operation.extracted_meter v.a.p a.nonneg).power_bound a).meas ?_⟩
  · intro t z
    rw [e]
    exact ⟨(split_nonneg r t z).1,le_add_of_nonneg_right (split_nonneg r t z).2⟩
  intro t z
  rw [e]
  exact ⟨(split_nonneg r t z).2,le_add_of_nonneg_left (split_nonneg r t z).1⟩

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
