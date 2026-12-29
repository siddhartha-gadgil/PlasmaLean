/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRecord

/-! # The measured count at all spacetime locations -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

variable {P : Parameters} {u : Mild.Cell} {M L : ℝ} {b : Calibrated}
    {D W : Set Space} {y : SI.System W} {i : Fin 4} {a : ℝ → Space → Mild.Cell}

/-- Each accepted draw carries exactly one unit of fusion count. -/
theorem local_count (h : Planar.Kinetic.Packed P M L u) (b : Calibrated) :
    localDraw b P u univ = ENNReal.ofReal (10^20 * Operation.events b P u) := by
  have i := Reaction.event P u
  have p : 0 ≤ᵐ[angles P] (fun z => strength b u * Reaction.weight P u z) :=
    i.nonneg.mono fun _ a => mul_nonneg (strength_nonneg h b) a
  have j : Integrable (fun z => strength b u * Reaction.weight P u z) (angles P) :=
    i.finite.const_mul _
  rw [localDraw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal j p,integral_const_mul]
  change ENNReal.ofReal (strength b u *
    ∫ z, Reaction.weight P u z ∂draws.restrict (Local.active P.c)) = _
  rw [← Reaction.events_eq,strength,mul_assoc,← (Operation.cover h).gate b 0,
    (Operation.cover h).count b 0]

/-- Projection of the event law on the complete space-time sigma algebra
recovers the actual SI rate, with no conditioning on the outgoing momenta. -/
theorem event_count (g : Operation.Cells P M L a) (h : Thermal y b P a) (D : Set Space)
    {T : Set (ℝ × Space)} (s : MeasurableSet T) :
    (reactions D y b P a).map (fun z => (z.1,z.2.1)) T =
      ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ x in D, T.indicator
        (fun v => ENNReal.ofReal (10^20 * Operation.events b P
          (a v.1 (SI.light⁻¹ • v.2)))) (t,x) := by
  have e : Measurable (fun z : Mark => (z.1,z.2.1)) := measurable_fst.prodMk measurable_snd.fst
  rw [Measure.map_apply e s,reactions_apply g h D (e s)]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro x
  by_cases m : (t,x) ∈ T
  · simp [Set.preimage,m,local_count (g.packed t (SI.light⁻¹ • x)) b]
  · simp [Set.preimage,m]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
