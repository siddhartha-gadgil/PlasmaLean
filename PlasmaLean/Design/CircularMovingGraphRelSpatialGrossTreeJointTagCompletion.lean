/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTagIntegral

/-! # The full stochastic integral on tagged paths, including uniform convergence -/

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


open Stochastic

namespace Tags

variable {Y : Type} [m : MeasurableSpace Y]
    {K : Kernel State Y} [IsMarkovKernel K] {t v : I}
    {f : Enlarged × Y → ℝ} {X Z : I → Enlarged → ℝ}


variable [IsFiniteMeasure F]

theorem pull_integral {B C : Type} [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure B} {ν : Measure C} {g : B → C} {a : C → ℝ}
    (l : MeasurePreserving g μ ν) (h : Integrable a ν) :
    (∫ z, a (g z) ∂μ) = ∫ z, a z ∂ν := by
  rw [← l.map_eq] at h
  exact (integral_map l.measurable.aemeasurable h.aestronglyMeasurable).symm.trans
    (by rw [l.map_eq])

theorem completion {r : Fin 3 → Enlarged × ℝ → ℝ}
    (p : Levy.Standard (enlargedLaw F) enlargedPast U)
    (a : SquareRow (labClock (enlargedLaw F)) enlargedPast U r X) :
    SquareRow (labClock (tagged F K)) (past Y) (fun j => liftLeft Y (U j))
      (fun j => r j ∘ Prod.map Prod.fst id) (liftLeft Y X) := by
  obtain ⟨H,A,h,k,l,z,b⟩ := a.completion
  have c := clock_preserving (K:=K) (F:=F)
  have d := preserving (K:=K) (F:=F)
  refine ⟨square a.martingale,fun j => (a.coefficients j).comp_measurePreserving c,
    fun n j => H n j ∘ Prod.map Prod.fst id,fun n => liftLeft Y (A n),
    fun n => row_left p (h n),?_,?_,?_,?_⟩
  · exact fun n => (c.integrable_comp (k n).aestronglyMeasurable).mpr (k n)
  · exact l.congr' (Eventually.of_forall fun n => (pull_integral c (k n)).symm)
  · intro ε e
    filter_upwards [z ε e] with n m t
    have j := ((h n).covariation (fun j => p j 0)).left.square t
    exact (pull_integral d (j.sub (a.martingale.square t)).integrable_sq).trans_lt (m t)
  intro ε e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (b ε e)
    (fun _ => bot_le) (fun n => ?_)
  let T := {z | ∃ t, (ε:ℝ) < dist (A n t z) (X t z)}
  have j := Measure.le_map_apply d.measurable.aemeasurable T (μ:=tagged F K)
  rw [d.map_eq] at j
  exact j

end Tags

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
