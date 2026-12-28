/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostDebit
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceRecord

/-! # Startup allocation on each cut of the same record -/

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

namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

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
    {S : Set Space} {q : Space → ℝ} {u : ℝ}

/-- The whole cut encloses the complete initial photon stock. -/
theorem full_debit (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w)
    d.W B lo hi C Λ) (a : Preload d Λ S q) :
    debit S q (p.U 1) = 10^20*Fusion.keV * ∫ z in S, q z := by
  apply a.total
  rw [p.labels.cuts.last]
  refine a.inside.trans ?_
  have n := p.labels.cuts
  have pos := (n.inner.trans n.middle).trans n.outer
  have sub := n.sub_E (r := volume.real (inner d Λ) / volume.real p.E)
    ⟨div_nonneg n.inner.le pos.le,(div_le_one pos).mpr (n.middle.trans n.outer).le⟩
  rw [inner,n.first] at sub
  exact sub

/-- Every cut is charged only for its intersection with the photon region. -/
theorem recorded_cut (rec : d.Record p o draw E₀ B₀ Z F r) (a : Preload d Λ S q)
    (hu : u ∈ Ioc (0:ℝ) 1) :
    Split ((((o.history r).volume u).species .electron).inventory 0)
      (Cuts.mass (p.U u) r.input.state.signals.lab 0) (debit S q (p.U u)) := by
  rw [rec.readings.passed.recorded.particles u hu 0 (by norm_num [Retain.I]) .electron]
  exact startup r a (p.labels.cuts.reg u (Ioc_subset_Icc_self hu)).bd.measure_lt_top.ne

/-- The exact measured startup split uses a *reduced* preparation loss.
It does not require a changed absorbed-gain denominator. -/
theorem recorded (rec : d.Record p o draw E₀ B₀ Z F r) (a : Preload d Λ S q) :
    let h := o.history r
    let n := ((h.volume 1).species .electron).inventory 0
    let lab := Cuts.mass (p.U 1) r.input.state.signals.lab 0
    let cost := debit S q (p.U 1)
    Split n lab cost ∧ 0.584*Fusion.keV*n ≤ residual n lab cost ∧
      lab + cost + residual n lab cost = (h.startupAbsorbed : ℝ) := by
  have j := recorded_cut rec a full_cut
  exact ⟨j,j.loss,(exact_balance _ _ _).trans rec.readings.passed.ledger.startup.symm⟩

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
