/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointPush

/-! # The neutron entry measure is exactly the marked birth projection -/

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

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


variable {u : Cuts.Capped W} {κ : ℝ} {b : Calibrated} {P : Parameters}
    {w : ℝ → Space → Mild.Cell}


variable {M L : ℝ} {D : Set Space} {y z : SI.System W} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}


theorem Daughter.neutron_slice (e : Daughter u b P w 5 0 κ)
    (t : ℝ) (x : Space) :
    sourceSlice u t x = birthN b P (w t (SI.light⁻¹ • x)) := by
  unfold sourceSlice PhaseMoment.cap birthN momentum
  rw [← withDensity_indicator measurableSet_ball]
  apply withDensity_congr_ae
  filter_upwards [e.source t x] with v k
  change _ = ENNReal.ofReal (10^20 * rawLaw b P (w t (Spatial.back x)) (5,v))
  rw [k]
  by_cases j : v ∈ ball (0:Space) u.R
  · rw [indicator_of_mem j,indicator_of_mem j]
  · rw [indicator_of_notMem j,indicator_of_notMem j,ENNReal.ofReal_zero]

def normalize (s : State) : State := (s.1,s.2.1,ratio • s.2.2)

theorem normalize_meas : Measurable normalize := by unfold normalize; fun_prop

def phaseN := normalize ∘ read Local.neutron

theorem phaseN_meas : Measurable phaseN :=
  normalize_meas.comp (read_meas Reaction.outlet_neutron)

/-- Integrating over time and location preserves the momentum selected
by the common two-body mark, in the observer's coordinates. -/
theorem neutron_map (g : Operation.Cells P M L w) (h : Thermal y b P w)
    (e : Daughter u b P w 5 0 κ) (n : NeutronObserver z u κ) (D : Set Space) :
    (reactions D y b P w).map phaseN = created D z 3 := by
  ext T k
  rw [phaseN,← Measure.map_map normalize_meas (read_meas Reaction.outlet_neutron),
    Measure.map_apply normalize_meas k,(product_maps g h D (normalize_meas k)).2,created_apply D z 3 k]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro x
  rw [n.slice,e.neutron_slice,Measure.map_apply (by fun_prop)
    ((show Measurable (fun v : Space => (t,x,v)) by fun_prop) k)]
  rfl

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
