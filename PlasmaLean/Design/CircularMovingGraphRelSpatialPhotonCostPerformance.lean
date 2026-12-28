/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostGain

/-! # Conservative photon accounting at the measured device -/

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

/-- With all original preparation losses retained one must add the
photon cost to startup. This changes no other reading. -/
theorem surcharge (rec : d.Record p o draw E₀ B₀ Z F r) (a : Preload d Λ S q) :
    Surcharge (o.history r) (debit S q (p.U 1)) := by
  have j := rec.readings.margins
  have k := recorded_cut rec a full_cut
  refine ⟨k.pos,?_,?_,j.auxiliary 1 full_cut⟩
  · rw [rec.readings.passed.ledger.startup]
    linarith only [k.cap]
  rw [j.startup]
  exact mul_pos (mul_pos (by norm_num) kev_pos) j.positive

/-- Both conventions use the same accepted events and the same
zero auxiliary input. The adjusted lower bound exceeds 16.30698. -/
theorem revised_gain (rec : d.Record p o draw E₀ B₀ Z F r) (a : Preload d Λ S q) :
    let h := o.history r
    let g := addDebit h (debit S q (p.U 1)) (a.debit_nonneg _)
    816.98 / 50.1 ≤ g.fusion.total 10 / inputAt g 10 ∧
      816.98 / 50.1 < (PulseEvents.literal g).fusion.total 10 / inputAt g 10 :=
  ⟨(surcharge rec a).gain rec.readings.margins.calibrated,
    (surcharge rec a).gain_strict rec.readings.physical⟩

/-- The 16-fold contract still holds under the larger startup charge.
Transport, local operating limits, and all pulse rates are unchanged. -/
theorem revised_performance (rec : d.Record p o draw E₀ B₀ Z F r) (a : Preload d Λ S q) :
    FinitePulsePerformance (spatialTarget p.labels.cuts.geometry)
      (addDebit (o.history r) (debit S q (p.U 1)) (a.debit_nonneg _)) := by
  obtain ⟨⟨tr,op⟩,_,aux,_,_⟩ := rec.performance
  have e := surcharge rec a
  have j := e.revised_pos (t:=10) (by norm_num [Retain.I])
  refine ⟨⟨?_,?_⟩,add_nonneg e.paid.le e.nonnegative,aux,j,?_⟩
  · obtain ⟨a,b,c,d⟩ := tr
    exact ⟨a,b,c,d⟩
  · exact ⟨op.core,op.edge,op.aux,op.fueling,op.wall,op.localInputs,op.alphaAvailable⟩
  exact (le_div_iff₀ j).mp (le_trans (by norm_num : (16:ℝ) ≤ 816.98 / 50.1)
    (revised_gain rec a).1)

/-- For a positive surcharge this is genuinely a revised history.
It cannot be passed off as the old fixed-price preparation ledger. -/
theorem revised_ne_ledger (rec : d.Record p o draw E₀ B₀ Z F r) (a : Preload d Λ S q)
    (pos : 0 < debit S q (p.U 1)) :
    ¬ Retain.SpatialLedger p.labels.cuts.geometry
      (Cuts.occupied (occupiedZone d Λ) p.E)
      (addDebit (o.history r) (debit S q (p.U 1)) (a.debit_nonneg _)) := by
  intro l
  exact (ne_of_gt (lt_add_of_pos_right ((o.history r).startupAbsorbed : ℝ) pos))
    (l.startup.trans rec.readings.passed.ledger.startup.symm)

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
