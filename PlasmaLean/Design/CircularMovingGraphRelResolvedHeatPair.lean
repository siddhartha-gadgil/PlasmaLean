/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatAccount
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalEnergy

/-! # Electron and thermal helium energy on the measured smooth run -/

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

def phase (t : ℝ) (z : Space) : Cell := Operation.restore r.cells t z
def stock := (r.system.u 2).moment (SI.kinetic 2) + (r.system.u 3).moment (SI.kinetic 3)
def input := (r.system.born 2 + r.system.work 2) + (r.system.born 3 + r.system.work 3)
def flow := r.system.energyFlux 2 + r.system.energyFlux 3
def work := r.system.work 2 + r.system.work 3

theorem stock_eq (t : ℝ) (z : Space) : stock r t z = Withdrawal.scale * Withdrawal.carriers (phase r t z) := by
  simp only [stock,Pi.add_apply,measured_slot r.thermal,Withdrawal.carriers,Withdrawal.scale,mul_add]
  rfl

theorem input_eq (t : ℝ) (z : Space) :
    input r t z = Withdrawal.scale * (Operation.deposit v.a.p (phase r t z) -
      Operation.radiation v.a.p (phase r t z) - Operation.extracted v.a.p b.P (phase r t z)) +
      work r t z := by
  have a : Packed b.P (b.P.A+10*b.N) L (phase r t z) :=
    (Operation.cells_of_traces b.box r.traces).si.packed t z
  rw [← thermal_pair a]
  simp only [input,work,Pi.add_apply,Operation.born r.thermal]
  change (Withdrawal.scale * Operation.kinetic v.a.p b.P (phase r t z) 2 + r.system.work 2 t z) +
    (Withdrawal.scale * Operation.kinetic v.a.p b.P (phase r t z) 3 + r.system.work 3 t z) = _
  ring

theorem flux_zero (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I)
    {z : Space} (j : z ∉ D) (i : Fin 4) :
    r.system.flux i t z = 0 ∧ r.system.energyFlux i t z = 0 := by
  have k : Operation.restore r.cells t z = 0 := h.vanish t ht z j
  have m := Operation.vacant r.thermal k
  refine ⟨m.quiet i,?_⟩
  rw [SI.System.phase_energyFlux,m i,integral_zero_measure]

theorem off (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I) :
    ∀ᵐ z, z ∉ D → stock r t z = 0 ∧ input r t z = 0 ∧ flow r t z = 0 := by
  filter_upwards with z j
  have a := (Operation.cells_of_traces b.box r.traces).nonneg
  have k : phase r t z = 0 := h.vanish t ht z j
  have f := flux_zero r h ht j
  rw [stock_eq,input_eq,k,Withdrawal.carriers_zero,mul_zero,
    (Operation.deposit_meter (P:=b.P) (L:=L) v.a.p a).vacuum,
    (Operation.radiation_meter (P:=b.P) (L:=L) v.a.p a).vacuum,
    (Operation.extracted_meter (P:=b.P) (L:=L) v.a.p a).vacuum]
  simp only [work,flow,Pi.add_apply,SI.System.work,(f 2).1,(f 3).1,(f 2).2,(f 3).2,
    inner_zero_right,mul_zero,sub_zero,add_zero,and_self]

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
