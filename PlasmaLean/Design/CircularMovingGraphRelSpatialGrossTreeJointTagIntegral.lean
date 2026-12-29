/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointTagLimit

/-! # The stochastic integral is unchanged by revealing the prior history -/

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

theorem integral_left {r g : Enlarged × ℝ → ℝ}
    (p : Covariation (labClock (enlargedLaw F)) enlargedPast X X g)
    (a : Stochastic.Integral (labClock (enlargedLaw F)) enlargedPast X r Z) :
    Stochastic.Integral (labClock (tagged F K)) (past Y) (liftLeft Y X)
      (r ∘ Prod.map Prod.fst id) (liftLeft Y Z) := by
  obtain ⟨A,b,l,φ,k,h⟩ := a.sums
  refine ⟨square a.martingale,fun n => liftLeft Y (A n),approximation b,?_,φ,k,?_⟩
  · simp_rw [sums_left]
    exact mean l (fun n t => (p.sums (A n) (b.past n) n).left.square t)
  simp_rw [sums_left]
  exact inherits h

theorem row_left {r : Fin 3 → Enlarged × ℝ → ℝ}
    (p : Levy.Standard (enlargedLaw F) enlargedPast U)
    (a : Row (labClock (enlargedLaw F)) enlargedPast U r X) :
    Row (labClock (tagged F K)) (past Y) (fun j => liftLeft Y (U j))
      (fun j => r j ∘ Prod.map Prod.fst id) (liftLeft Y X) := by
  obtain ⟨V,v,rfl⟩ := a
  refine ⟨fun j => liftLeft Y (V j),fun j => integral_left (p j j) (v j),?_⟩
  funext t z
  simp only [liftLeft,Finset.sum_apply]

end Tags

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
