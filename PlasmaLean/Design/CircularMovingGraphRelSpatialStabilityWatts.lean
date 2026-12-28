/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySignals

/-! # Simultaneous all-time errors for fusion and deposition powers -/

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

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}

open Burn.Operating

theorem Small.watts (k : Small q x y u δ) (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (size : P.A+10*N ≤ s.v.M) (pm : 0 ≤ P.A+10*N)
    (tr : Traced r u) (ht : t ∈ Retain.I)
    {f : Cell → ℝ} {b C g : ℝ} (pg : 0 ≤ g) (p : g*b ≤ powerCost s a.p P) (p' : g*C ≤ powerCost s a.p P)
    (meter : Operation.Meter P (P.A+10*N) L b f)
    (lip : ∀ {w z}, Operation.Covered P s L w → Operation.Covered P s L z →
      |f w-f z| ≤ C*‖w-z‖)
    {i j : PulseRate 10}
    (lo : g * f ((inventory x).cell t) = 10^20*(Fusion.keV*i.rate t))
    (hi : g * f ((inventory y).cell t) = 9*10^19*(Fusion.keV*j.rate t)) :
    |(∫ z in q.E, g*f (Operation.restore u t z)) -
      (Burn.Operating.power q.tested.cuts.geometry q.ρ i j).rate t| ≤ powerCost s a.p P * ((SI.light*Λ)^3*δ) := by
  have a := meter_gap (f:=fun x => g*f x) cfg h size pm tr ht lo hi
    (C:=powerCost s a.p P) (fun x hx => by
      obtain ⟨l,m⟩ := meter.bound x hx
      rw [abs_mul,abs_of_nonneg pg,abs_of_nonneg l]
      exact (mul_le_mul_of_nonneg_left m pg).trans p)
    (fun i j => scaled_meter pg (lip i j) p')
  have m : IntegrableOn (fun z => g*f (Operation.restore u t z)) q.E :=
    (meter.bounded (Operation.cells_of_traces pm tr).si g).slice
      q.tested.cuts.reg_E.bd.measure_lt_top.ne ht
  have v := k.power ht (powerCost_nonneg _ _ _) m a
  convert v using 3
  simp only [Burn.Operating.power,Burn.Operating.pair]
  ring

theorem Small.alpha (k : Small q x y u δ) (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (size : P.A+10*N ≤ s.v.M) (pm : 0 ≤ P.A+10*N)
    (tr : Traced r u) (ht : t ∈ Retain.I) :
    |mass q.E (Operation.powers a.p P u).alpha t -
      (Burn.Operating.power q.tested.cuts.geometry q.ρ x.deposited y.deposited).rate t| ≤
      powerCost s a.p P * ((SI.light*Λ)^3*δ) := by
  have pg : 0 ≤ (10:ℝ)^20*Fusion.keV := mul_nonneg (by norm_num) joule.le
  exact k.watts cfg h size pm tr ht pg
    (le_max_of_le_right (mul_le_mul_of_nonneg_left (le_max_left ..) pg))
    (le_max_of_le_right (mul_le_mul_of_nonneg_left (le_max_right ..) pg))
    (Operation.deposit_meter a.p pm) (fun i j => alpha_lip i j _)
    (by rw [Operation.reference_alpha _ ht]; ring)
    (by rw [Operation.reference_alpha _ ht]; ring)

theorem Small.nuclear (k : Small q x y u δ) (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (size : P.A+10*N ≤ s.v.M) (pm : 0 ≤ P.A+10*N)
    (tr : Traced r u) (ht : t ∈ Retain.I) :
    |mass q.E (Operation.powers a.p P u).release t -
      (Burn.Operating.power q.tested.cuts.geometry q.ρ x.output y.output).rate t| ≤
      powerCost s a.p P * ((SI.light*Λ)^3*δ) := by
  have pg : 0 ≤ (10:ℝ)^20*Fusion.fusionEnergy := by norm_num [Fusion.fusionEnergy,Fusion.keV]
  exact k.watts cfg h size pm tr ht pg
    (le_max_of_le_left (mul_le_mul_of_nonneg_left (le_max_left ..) pg))
    (le_max_of_le_left (mul_le_mul_of_nonneg_left (le_max_right ..) pg))
    (Operation.events_meter a.p pm) (fun i j => event_lip i j _)
    (by rw [Operation.reference_events _ cfg.hc cfg.hq ht]
        simp only [Rel.Kernel.Zone.output,Fusion.fusionEnergy]; ring)
    (by rw [Operation.reference_events _ cfg.hc cfg.hq ht]
        simp only [Rel.Kernel.Zone.output,Fusion.fusionEnergy]; ring)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
