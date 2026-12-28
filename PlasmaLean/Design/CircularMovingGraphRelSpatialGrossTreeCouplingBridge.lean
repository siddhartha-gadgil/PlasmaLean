/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingExtend

/-! # Kernel evolution between augmented phase snapshots -/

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

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {K L : Kernel State State}

/-- A step either leaves the state fixed, or both phase clocks belong
to the current interval. In both cases the position obeys the speed bound. -/
def feasible (r s : ℝ) (x z : State) :=
  causal (x,z) ∧ (x = z ∨ (x.1 ∈ Icc r s ∧ z.1 ∈ Icc r s))

/-- The relation is closed, so no instantaneous speed violation is created
when a sequence of phase laws converges. -/
theorem feasible_closed (r s : ℝ) :
    IsClosed {z : State × State | feasible r s z.1 z.2} := by
  change IsClosed (({z : State × State | z.1.1 ≤ z.2.1} ∩
      {z | ‖z.2.2.1 - z.1.2.1‖ ≤ SI.light * (z.2.1 - z.1.1)}) ∩
    ({z | z.1 = z.2} ∪ ({z | z.1.1 ∈ Icc r s} ∩ {z | z.2.1 ∈ Icc r s})))
  exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))).inter
    ((isClosed_eq continuous_fst continuous_snd).union
      ((isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
        (isClosed_Icc.preimage (continuous_fst.comp continuous_snd))))

/-- Law of a single step. The two kernels act on the same fixed state
space, including states frozen outside their physical lifetime. -/
structure Bridge (D : Set Space) (y : SI.System W) (i : Fin 4) (r s : ℝ)
    (K L : Kernel State State) : Prop where
  regular : Regular D
  start : r ∈ I
  finish : s ∈ I
  ordered : r ≤ s
  endpoint : IsMarkovKernel K
  occupation : IsFiniteKernel L
  bound : ∀ x, L x univ ≤ ENNReal.ofReal (s-r)
  last : K ∘ₘ snapshot D y i r = snapshot D y i s
  visits : L ∘ₘ snapshot D y i r = occupied D y i r s
  support : ∀ᵐ x ∂snapshot D y i r, ∀ᵐ z ∂K x, feasible r s x z
  clock : ∀ᵐ x ∂snapshot D y i r, ∀ U : Set ℝ, MeasurableSet U →
    L x (Prod.fst ⁻¹' U) = ∫⁻ z, volume (U ∩ Ioc x.1 z.1) ∂K x
  tests_reg : ∀ u ∈ tests y i, Continuous u.1 ∧ Measurable u.2.1 ∧
    Integrable u.2.1 (occupied D y i r s)
  dynkin : ∀ u ∈ tests y i, ∀ᵐ x ∂snapshot D y i r,
    Integrable u.1 (K x) ∧ Integrable u.2.1 (L x) ∧
      (∫ z, u.1 z ∂K x) - u.1 x = ∫ z, u.2.1 z ∂L x

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
