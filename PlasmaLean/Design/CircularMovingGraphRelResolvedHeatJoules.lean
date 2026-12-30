/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatStore

/-! # Closed energy accounts in joules for the smooth preparation -/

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
open MaxwellGroup RelBackground

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} {r : Measurement d}

/-- The two energy conventions for the prescribed winding are valid
on the same trajectory. Photons are charged at emission. -/
def Balanced {d : BalancedPulse b W S₀ w Λ L F hi rate} (r : Measurement d) (D : Set Space)
    (Δ : ℝ) : Prop :=
  ∃ k : MemLp (v.H ∘ Dilation.back Λ) 2 volume, ∀ A : MaxwellGroup.State,
    A = 0 ∨ A = coilState k → ∀ t ∈ Icc (0:ℝ) 10,
    jouleUnit * Every.stored (field v d.width d.length) A d.evolution.J r.cells t +
      (∫ z, Distributed.gain D (Operation.powers v.a.p b.P r.cells).rad t z) +
      (∫ z, absorbed D b.P Δ (controller v.a.p b.P r.cells) t z) =
    jouleUnit * Every.stored (field v d.width d.length) A d.evolution.J r.cells 0

theorem controller_balance {d : BalancedPulse b W S₀ w Λ L F hi (fun i p => α i/p^3)}
    {r : Measurement d} (ha : ∀ i, 0 ≤ α i) (h : Envelope v Λ D r.cells) (pd : 0 < Δ) :
    Balanced r D Δ := by
  obtain ⟨k,j⟩ := conserve (r.energy ha) (source h)
  refine ⟨k,?_⟩
  intro A i t ht
  rw [add_assoc,← inventory h pd ht,absorbed_eq (source h) pd]
  exact j A i t ht

/-- The same compact installation works for every positive permitted
temperature rise. The required capacity density depends on this
margin and the reaction parameters only. -/
structure Stored {d : BalancedPulse b W S₀ w Λ L F hi rate} (r : Measurement d) (D : Set Space)
    (Δ : ℝ) : Prop where
  warm : 0 < provision b.P Δ
  sized : Integrable (capacity D (provision b.P Δ)) ∧
    (∫ z, capacity D (provision b.P Δ) z) ≤
      (SI.light*Λ)^3 * volume.real v.W * provision b.P Δ
  isolated : Envelope v Λ D r.cells
  controller : ∀ q, q = controller v.a.p b.P r.cells ∨ q = Distributed.cooling v.a.p b.P r.cells →
      Distributed.Source D (Distributed.ceiling b.P) q ∧
      Passive D q (provision b.P Δ) Δ (temperature D q (provision b.P Δ))
  balance : Balanced r D Δ

theorem stored {d : BalancedPulse b W S₀ w Λ L F hi (fun i p => α i/p^3)}
    {r : Measurement d} (ha : ∀ i, 0 ≤ α i) (h : Envelope v Λ D r.cells) (pd : 0 < Δ) :
    Stored r D Δ :=
  ⟨provision_pos _ pd,capacity_bound h pd,h,stores h pd,controller_balance ha h pd⟩

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
