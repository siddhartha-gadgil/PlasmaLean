/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatCarriers

/-! # Physical chamber energies without suppressed density factors -/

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

/-- Energies in keV and counts in particles. Spatial restrictions and
the factor converting the cell density to number per cubic metre are
both part of the reading. -/
def tally (f : Cell → ℝ) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, ∫ z in vesselSI v Λ, 10^20 * f (phase r s z)

def extract := tally r (Operation.extracted v.a.p b.P)
def radiation := tally r (Operation.radiation v.a.p)
def deposit := Accounts.deposited v.a.p r.cells (vesselSI v Λ)
def count := Accounts.events v.a.p b.P r.cells (vesselSI v Λ)
def number := Accounts.electrons r.cells (vesselSI v Λ)
def kinetic (t : ℝ) := (∫ z in vesselSI v Λ, stock r t z) / Fusion.keV

theorem tally_eq (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I)
    {f : Cell → ℝ} (z : f 0 = 0) :
    tally r f t = 10^20 * cumulative r.cells f univ t := by
  rw [tally,cumulative,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro u hu
  have i := Icc_subset_Icc_right ht.2 hu
  dsimp only
  rw [integral_const_mul,regional r h i z,setIntegral_univ]
  rfl

theorem number_eq (h : Envelope v Λ D r.cells) : number r = 10^20 * electrons r.cells := by
  have e := regional r h (f:=fun a => rawCount a 2) (show (0:ℝ) ∈ Retain.I by simp [Retain.I]) (raw_zero 2)
  rw [number,Accounts.electrons,integral_const_mul]
  exact congrArg ((10:ℝ)^20 * ·) e

theorem kinetic_eq (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I) :
    kinetic r t = 10^20 * rateSum r.cells Withdrawal.carriers t := by
  have p : 0 < Fusion.keV := by norm_num [Fusion.keV]
  simp only [kinetic,stock_eq,integral_const_mul,regional r h ht Withdrawal.carriers_zero,
    Withdrawal.scale]
  field_simp

theorem scaled (h : Envelope v Λ D r.cells) (ht : t ∈ Retain.I) :
    extract r t = 10^20 * cumulative r.cells (Operation.extracted v.a.p b.P) univ t ∧
    count r t = 10^20 * cumulative r.cells (Operation.events v.a.p b.P) univ t ∧
    deposit r t = 10^20 * cumulative r.cells (Operation.deposit v.a.p) univ t ∧
    radiation r t = 10^20 * cumulative r.cells (Operation.radiation v.a.p) univ t :=
  ⟨tally_eq r h ht (Operation.extracted_meter (P:=b.P) (L:=L) v.a.p b.box).vacuum,
   tally_eq r h ht (Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box).vacuum,
   tally_eq r h ht (Operation.deposit_meter (P:=b.P) (L:=L) v.a.p b.box).vacuum,
   tally_eq r h ht (Operation.radiation_meter (P:=b.P) (L:=L) v.a.p b.box).vacuum⟩

end Pair

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
