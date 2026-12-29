/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSection

/-! # Expected crossing measure per random split -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


variable {S : Set State}

theorem per_piece (m : Measurable r) (b : ∀ x, r x ≤ 3) (s : MeasurableSet S)
    (z : Piece) :
    proposals ((fun a => (a,z)) ⁻¹' visits r S) =
      ENNReal.ofReal (1/30) * ∫⁻ t in Ioc (0:ℝ) 10, charge r S t z := by
  have k : Measurable (fun a : Proposal => (a,z)) := measurable_id.prodMk measurable_const
  rw [proposals,smul_apply,smul_eq_mul,Measure.prod_apply (k (visits_meas m s))]
  congr 1
  exact lintegral_congr (fun t => section_time r b S z t)

theorem per_stage [IsFiniteMeasure μ] (m : Measurable r) (b : ∀ x, r x ≤ 3)
    (s : MeasurableSet S) :
    (accepted r μ).map crossing S =
      ENNReal.ofReal (1/30) *
        ∫⁻ t in Ioc (0:ℝ) 10, ∫⁻ z, value r S z ∂(μ.restrict (live t)).map (atTime t) := by
  rw [Measure.map_apply crossing_meas s,accepted,Measure.restrict_apply (crossing_meas s)]
  change (proposals.prod μ) (visits r S) = _
  rw [Measure.prod_apply_symm (visits_meas m s)]
  simp_rw [per_piece m b s]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [← lintegral_lintegral_swap (f:=charge r S) (charge_meas m s).aemeasurable]
  apply lintegral_congr
  intro t
  have j : Measurable (value r S) := m.ennreal_ofReal.indicator s
  rw [lintegral_map j (atTime_meas t),← lintegral_indicator (live_meas t)]
  rfl

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
