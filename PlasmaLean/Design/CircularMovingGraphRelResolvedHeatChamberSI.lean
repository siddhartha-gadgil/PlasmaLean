/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatCrossover

/-! # Chamber measurements with SI counts and energies in keV -/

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

variable {δ : ℝ}

/-- All measurements refer to the physical vessel in metres at
times in seconds. The four energy readings are in keV, work in joules. -/
structure Chamber (δ : ℝ) : Prop where
  launch : number r = Setup.particles r.cells 2
  positive : 0 < number r
  crossover : Control.Crosses (fun t => extract r t - deposit r t)
  lower : ∀ t ∈ Ioc (0:ℝ) 10, Lower (number r) t (extract r t)
    (count r t) (deposit r t) (radiation r t)
  change : ∀ t ∈ Retain.I, kinetic r 0 - kinetic r t =
    extract r t + radiation r t - deposit r t - electricalWork r t / Fusion.keV
  work : ∀ t ∈ Retain.I,
    (∫ z in vesselSI v Λ, ‖work r t z‖) ≤ Fusion.keV * δ * number r
  drop : ∀ t ∈ Ioc (0:ℝ) 10, 0.033999*number r*t < kinetic r 0 - kinetic r t

theorem at_wall (h : Envelope v Λ D r.cells) (e : Ledger r δ) : Chamber r δ := by
  have hz : (0:ℝ) ∈ Retain.I := by norm_num [Retain.I]
  have n := number_eq r h
  refine ⟨n.trans (particles r.cells).symm,n.symm ▸ mul_pos (by norm_num) e.lower.positive,
    crossover r h e.lower,fun _ => lower_volume r h e.lower,?_,?_,?_⟩
  · intro t ht
    obtain ⟨a,_,c,z⟩ := scaled r h ht
    have j := e.exact_work t ht
    unfold decrease Withdrawal.scale at j
    rw [kinetic_eq r h hz,kinetic_eq r h ht,a,c,z]
    have p : 0 < Fusion.keV := by norm_num [Fusion.keV]
    apply (mul_right_cancel₀ p.ne')
    rw [sub_mul _ (_ / _),div_mul_cancel₀ _ p.ne']
    linarith only [j]
  · intro t ht
    apply (e.small t ht).cost.trans_eq
    rw [n,Withdrawal.scale]
    ring
  intro t ht
  have j := e.drop t ht
  unfold decrease at j
  rw [kinetic_eq r h hz,kinetic_eq r h (Ioc_subset_Icc_self ht),n]
  linarith only [j]

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
