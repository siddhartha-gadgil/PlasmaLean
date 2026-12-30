/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatChamberSI

/-! # An unavoidable capacity cost of storing the measured withdrawal -/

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
open Conduction Planar.Kinetic MaxwellGroup Bath.Burn.Retain
namespace Pair

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable {ρ ε K Δ : ℝ} {α : Fin 6 → ℝ} {D : Set Space}
    {b : Family J x (chargeUnit ε) M 10}
    {d : BalancedPulse b W S₀ w Λ L F hi rate} (r : Measurement d)

variable {δ : ℝ} {θ : ℝ → Space → ℝ}

theorem stored_upper {q : ℝ → Space → ℝ} (s : Distributed.Source D B q)
    (g : Passive D q C Δ θ) (ht : t ∈ Retain.I) :
    (∫ z, Distributed.gain D q t z) ≤ (∫ z, Distributed.capacity D C z) * Δ := by
  rw [← integral_mul_const]
  apply integral_mono (s.spatial_balance ht).1 (g.finite.mul_const _)
  intro z
  rw [← g.balance,Distributed.excess]
  have j : 0 ≤ Distributed.capacity D C z := indicator_nonneg
    (fun _ _ => g.positive.le) _
  exact mul_le_mul_of_nonneg_left (by linarith only [(g.safe t ht z).2]) j

theorem stored_eq {D' : Set Space} (h : Envelope v Λ D r.cells)
    (s : Distributed.Source D' B (controller v.a.p b.P r.cells)) (ht : t ∈ Retain.I) :
    (∫ z, Distributed.gain D' (controller v.a.p b.P r.cells) t z) =
      Fusion.keV * extract r t := by
  rw [(s.spatial_balance ht).2,(scaled r h ht).1,cumulative,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  change (∫ z, 10^20*Fusion.keV*Operation.extracted v.a.p b.P (Operation.restore r.cells u z)) = _
  rw [integral_const_mul,setIntegral_univ]
  ring

/-- The controller alone removes more than 2.95 times the entire paid
launch input. This comparison counts joules and makes no assertion that
they can be recovered as useful output. -/
theorem stored_lower {D' : Set Space} (h : Envelope v Λ D r.cells) (e : Ledger r δ)
    (s : Distributed.Source D' B (controller v.a.p b.P r.cells)) :
    2.95 * (Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z) <
      ∫ z, Distributed.gain D' (controller v.a.p b.P r.cells) 10 z := by
  have k := at_wall r h e
  have p := (max_lt_iff.mp (k.lower 10 (by norm_num)).1).1
  have j := mul_lt_mul_of_pos_left p (show 0 < Fusion.keV by norm_num [Fusion.keV])
  rw [stored_eq r h s (by norm_num [Retain.I]),e.lower.prepared.total,← k.launch]
  linarith only [j]

/-- A necessary integrated capacity condition for any ideal store
capturing the full controller output and respecting the temperature cap. -/
theorem capacity_floor {D' : Set Space} (h : Envelope v Λ D r.cells) (e : Ledger r δ)
    (s : Distributed.Source D' B (controller v.a.p b.P r.cells))
    (g : Passive D' (controller v.a.p b.P r.cells) C Δ θ) :
    2.95 * (Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z) <
      (∫ z, Distributed.capacity D' C z) * Δ :=
  (stored_lower r h e s).trans_le (stored_upper s g (by norm_num [Retain.I]))

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
