/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartReading

/-! # All marked visits on completed histories -/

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


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable [IsMarkovKernel K]

theorem Chain.reading (c : Chain F a J r K Q) (n : ℕ) :
    Restart.reading r n (Join.done state K Q) =
      ((Join.draw K Q).restrict (Join.count State Arc n)).map (atDraw r) := by
  have := c.finite
  have b := congrArg (Restart.reading r n) c.balance
  rw [reading_add,reading_add,reading_seed,zero_add,reading_extend,Join.draw_history] at b
  exact (Measure.add_right_inj _ _ _).mp b

theorem Chain.readings (c : Chain F a J r K Q) :
    Restart.readings r (Join.done state K Q) = (Join.draw K Q).map (atDraw r) := by
  have d : Pairwise (Function.onFun Disjoint (Join.count State Arc)) := by
    intro i j h
    exact disjoint_left.mpr fun p a b => h
      ((show i = Join.length p.1 from a).trans (show j = Join.length p.1 from b).symm)
  have b : (⋃ n, Join.count State Arc n) = univ :=
    eq_univ_of_forall fun p => mem_iUnion.mpr ⟨Join.length p.1,rfl⟩
  have w := Measure.restrict_iUnion (μ:=Join.draw K Q) d Join.count_meas
  rw [b,Measure.restrict_univ] at w
  have k := congrArg (Measure.map (atDraw r)) w
  rw [Measure.map_sum (draw_meas r).aemeasurable] at k
  simp only [Restart.readings,c.reading]
  exact k.symm

omit [IsMarkovKernel K] in
theorem last_reading (K : Choice) (Q : Measure Run) (r : Arc) :
    (Join.done state K Q).map (atEnd r) =
      ((Join.draw K Q).restrict (Join.unfinished State Arc)ᶜ).map (atDraw r) := by
  rw [Join.done,Measure.map_map (end_meas r) (Join.extend_meas state_meas),end_extend]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
