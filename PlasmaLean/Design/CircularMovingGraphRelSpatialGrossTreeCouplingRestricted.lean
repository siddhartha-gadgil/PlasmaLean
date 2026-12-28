/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingRecord

/-! # Conditioning on individual input sets and exact occupation durations -/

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

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {P Q : Measure (State × State)}
variable (p : Transition.Slab (tests y i) (incoming D y i r s) (outgoing D y i r s)
  (occupied D y i r s) P Q)
include p

/-- The weak conditional identity on an arbitrary Borel subset of the input. -/
theorem restricted {u : Transition.Jet State} (h : u ∈ tests y i)
    {U : Set State} (m : MeasurableSet U) :
    (∫ z in Prod.fst ⁻¹' U, u.1 z.2 ∂P) -
      (∫ z in U, u.1 z ∂incoming D y i r s) =
      ∫ z in Prod.fst ⁻¹' U, u.2.1 z.2 ∂Q := by
  let w : State → ℝ := U.indicator 1
  have a : Measurable w := measurable_const.indicator m
  have b (x : State) : ‖w x‖ ≤ 1 := by
    by_cases k : x ∈ U <;> simp [w,k]
  have e := p.conditioned _ h w a 1 b
  have j (f : State → ℝ) :
      (fun z : State × State => w z.1 * f z.2) =
      (Prod.fst ⁻¹' U).indicator (fun z => f z.2) := by
    funext z
    by_cases k : z.1 ∈ U <;> simp [w,k]
  have k : (fun z => w z * u.1 z) = U.indicator u.1 := by
    funext z
    by_cases k : z ∈ U <;> simp [w,k]
  rwa [j,j,k,integral_indicator (measurable_fst m),integral_indicator (measurable_fst m),
    integral_indicator m] at e

omit p in
/-- A smooth function of time alone has derivative equal to its generator. -/
theorem time_mem (y : SI.System W) (i : Fin 4) (a : ContDiff ℝ ∞ α) :
    (fun z => α z.1,fun z => deriv α z.1,0) ∈ tests y i := by
  rw [← tensor_time]
  exact tensor_mem y i a contDiff_const contDiff_const

/-- The occupation induced by any input event is its total terminal time
minus its total starting time. -/
theorem duration {U : Set State} (m : MeasurableSet U) :
    Q.real (Prod.fst ⁻¹' U) = (∫ z in Prod.fst ⁻¹' U, z.2.1 ∂P) -
      ∫ z in U, z.1 ∂incoming D y i r s := by
  have h := restricted p (time_mem y i (α:=id) contDiff_id) m
  simpa [setIntegral_const,smul_eq_mul] using h.symm

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
