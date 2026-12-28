/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailFixed

/-! # Uniform continuation with finite relative changes of the launch -/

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
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C S : ℝ} {I O : Set Space} {y₀ w : Space} {c₀ : Coordinates}
    {b : ℕ → Space} {z ι : ℕ → ℕ} {G : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {g : SpaceSlots} {α : Fin 6 → ℝ}

open Pulse.Retarded Pulse.Retarded.Tail

/-- One positive tolerance works for every larger device, every smaller
kernel and angular regularization, and all admissible launches.
The momentum threshold and sensors precede the tolerance. -/
theorem Prior.uniform_continuation {X : ℝ} (prior : Prior v H x y e T p P P₀ R N Q L s h C₀ X)
    (px : 0 ≤ X) (slack : Q + T*(‖charges e‖ * X) < L)
    (bd : LaunchCap.Bounds v H C₀) (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (ql : Q < L) (sg : Pulse.Sample.Singular L rate) :
    ∃ M > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
      ∀ Λ ≥ M, ∀ a ∈ Icc (0:ℝ) σ, ∀ ε ∈ Ioc (0:ℝ) σ, ∀ δ ∈ Ioc (0:ℝ) σ,
      ∀ k : MaxwellGroup.Kernel, k.UnitAt ε →
      ∀ r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h δ a,
        r.time = T ∧
          Mild.envelope Q (charges e) k r.pos.le (prefixHistory r.le r.u) r.time < L := by
  by_contra! bad
  let m (n : ℕ) : ℝ := n+1
  have pm (n : ℕ) : 0 < m n := by unfold m; positivity
  have ps (n : ℕ) : 1/m n ∈ Ioc (0:ℝ) 1 := by
    refine ⟨one_div_pos.mpr (pm n),?_⟩
    rw [div_le_iff₀ (pm n),one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  choose Λ large a ha ε he δ hd k unit r fail using
    (fun n => bad (m n) (pm n) _ (ps n))
  have gt : Tendsto Λ atTop atTop := tendsto_atTop_mono
    (fun n => (le_add_of_nonneg_right zero_le_one).trans (large n)) tendsto_natCast_atTop_atTop
  have decay : Tendsto (fun n => 1 / m n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pass := prior.full px slack bd wall pt ql sg r gt (fun n => (pm n).trans_le (large n))
    unit (squeeze_zero (fun n => (he n).1.le) (fun n => (he n).2) decay)
    (fun n => (he n).2.trans (ps n).2) (fun n => (hd n).1)
    (squeeze_zero (fun n => (hd n).1.le) (fun n => (hd n).2) decay)
    (squeeze_zero (fun n => (ha n).1) (fun n => (ha n).2) decay)
  obtain ⟨n,eq,lt⟩ := pass.exists
  exact (fail n eq).not_gt lt

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
