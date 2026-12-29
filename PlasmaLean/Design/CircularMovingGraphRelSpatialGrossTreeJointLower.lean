/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointReadings

/-! # A positive quantitative lower bound on joint reactions -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

end Gross.Tree

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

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


open Kinetic Kinetic.Joint

variable {X Y : Measure Book} {J : Measure Linked}
    (rec : d.Record p o draw E₀ B₀ Z F r)
    (j : Participants X Y (reactions p.E r.system d.a.p P r.cells) J)

include rec j

/-- The common event law has at least the calibrated number of
reactions for this occupied volume, including every time and location. -/
theorem Record.paired_lower :
    let nominal := p.labels.cuts.geometry.count
      (occupied (Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w) p.E)
    0 < (816.98 / 17589) * nominal ∧
      (816.98 / 17589) * nominal ≤ J.real univ := by
  intro nominal
  have pos : 0 < nominal := rec.readings.margins.positive
  refine ⟨by positivity,?_⟩
  have e := rec.readings.margins.release
  rw [PulseHistory.fusion,PulseEvents.total,Fusion.fusionEnergy,← rec.paired_count j] at e
  have w : 0 < Fusion.keV := by norm_num [Fusion.keV]
  apply (mul_le_mul_iff_right₀ w).mp
  change 816.98 * Fusion.keV * nominal ≤ 17589 * Fusion.keV * J.real univ at e
  linarith only [e]

/-- Strict positivity rules out an empty history law in the measured regime. -/
theorem Record.paired_positive : 0 < J.real univ :=
  (rec.paired_lower j).1.trans_le (rec.paired_lower j).2

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
