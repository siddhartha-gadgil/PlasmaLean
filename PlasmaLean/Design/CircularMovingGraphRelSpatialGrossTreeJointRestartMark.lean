/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartExposure

/-! # Separating exponential candidates into conversions and restarts -/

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

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


def acts (F : Measure Book) (a : State → ℝ) :=
  (exposure F).withDensity (fun x => ENNReal.ofReal (a (state x)))

def terminal (F : Measure Book) :=
  ((enlargedLaw F).prod (survival 10 • Measure.dirac (10:ℝ))).restrict forward

theorem arc_split (F : Measure Book) [IsFiniteMeasure F]
    (m : Measurable a) (b : ∀ x, a x ∈ Icc 0 3) :
    arcs F = acts F a + acts F (recycle a) + terminal F := by
  have m₁ : Measurable fun x => ENNReal.ofReal (a (state x)) := (m.comp state_meas).ennreal_ofReal
  have m₂ : Measurable fun x => ENNReal.ofReal (recycle a (state x)) :=
    ((recycle_meas m).comp state_meas).ennreal_ofReal
  have m₃ : Measurable fun z : Arc => survival z.2 := survival_meas.comp measurable_snd
  rw [arcs,clock,Measure.prod_add,Measure.restrict_add]
  congr 1
  rw [tickLaw,prod_withDensity_right (survival_meas.mul_const 3),
    restrict_withDensity forward_meas,acts,acts,
    ← withDensity_add_left m₁,exposure,
    prod_withDensity_right survival_meas,restrict_withDensity forward_meas,
    ← withDensity_mul _ m₃ (m₁.add m₂)]
  congr 1
  funext x
  change survival x.2 * 3 = survival x.2 * (ENNReal.ofReal (a (state x)) +
    ENNReal.ofReal (3 - a (state x)))
  rw [← ENNReal.ofReal_add (b _).1 (sub_nonneg.mpr (b _).2),add_sub_cancel]
  norm_num

theorem acts_le (F : Measure Book) [IsFiniteMeasure F]
    (m : Measurable a) (b : ∀ x, a x ∈ Icc 0 3) :
    acts F a ≤ arcs F := by
  rw [arc_split F m b]
  exact Measure.le_add_right (Measure.le_add_right le_rfl)

theorem recycled_bounds (b : ∀ x, a x ∈ Icc 0 3) :
    ∀ x, recycle a x ∈ Icc 0 3 :=
  fun x => ⟨sub_nonneg.mpr (b x).2,sub_le_self _ (b x).1⟩

end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
