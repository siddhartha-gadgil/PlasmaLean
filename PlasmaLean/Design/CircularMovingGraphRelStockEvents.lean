/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStockPartition

/-! # The measured reaction count contains the heated contribution exactly -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device


variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Grey Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}



open PhotonCost

theorem Record.reactions (rec : d.Record p o draw E₀ B₀ Z F r)
    (ht : t ∈ Retain.I) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    (PulseEvents.count (o.history r) u).total t =
      10^20 * cumulative r.cells (Operation.events d.a.p P) (p.U u) t := by
  rw [PulseRate.total,cumulative,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro w hw
  dsimp only
  rw [rec.readings.events u hu w ⟨hw.1,hw.2.trans ht.2⟩,integral_const_mul]

/-- Partition the observed count, with a nonnegative complement and
no added events, independently at every radius and time. -/
theorem Record.partition (rec : d.Record p o draw E₀ B₀ Z F r)
    (ht : t ∈ Retain.I) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    {S : Set Space} (m : MeasurableSet S) :
    let f := Operation.events d.a.p P
    let D := p.U u ∩ S
    let count := fun A => 10^20 * cumulative r.cells f A t
    (PulseEvents.count (o.history r) u).total t = count D + count (p.U u \ D) ∧
      0 ≤ count (p.U u \ D) := by
  intro f D count
  have h := p.labels.cuts.reg u (Ioc_subset_Icc_self hu)
  refine ⟨?_,mul_nonneg (by positivity) (cumulative_pos r ht)⟩
  rw [rec.reactions ht hu,PhotonCost.split r ht h.bd (h.op.measurableSet.inter m)
    inter_subset_left,mul_add]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
