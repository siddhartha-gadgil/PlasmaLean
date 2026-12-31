/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDampEntry

/-! # One discounted weight controls arrivals and occupation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

variable {V : ℝ × Space → ℝ} {b : ℝ}

/-- A pathwise bound on contact and a spacetime estimate on occupancy,
both paid for at entry into the process. -/
structure Discount (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book)
    (V : ℝ × Space → ℝ) (b : ℝ) : Prop where
  visits : ∀ U : Set Space, (∀ z ∈ chamber D y i 0 10, z.2.1 ∈ U → 1 ≤ V (z.1, z.2.1)) →
    P.real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤
      3 * ∫ z, V (z.1, z.2.1) ∂incoming D y i 0 10
  stock : b * (∫ z, V (z.1, z.2.1) ∂occupied D y i 0 10) ≤
    3 * ∫ z, V (z.1, z.2.1) ∂incoming D y i 0 10

theorem discount (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (c : Continuous V) (n : ∀ z, 0 ≤ V z) (l : 0 ≤ b)
    (a : ∀ z ∈ chamber D y i 0 10, V (z.1, z.2.1) ≤ u.1 z ∧ u.1 z ≤ 3 * V (z.1, z.2.1))
    (f : ∀ᵐ z ∂occupied D y i 0 10, u.2.1 z ≤ -(b * V (z.1, z.2.1))) :
    Discount D y i P V b := by
  have := incoming_finite d y i 0 10
  have j := incoming_inside d y i (by norm_num : (0:ℝ) ≤ 10)
  have g : Continuous (fun z : State => V (z.1, z.2.1)) := c.comp (by fun_prop)
  have r := compact d y i 0 10
  have x : (∫ z, u.1 z ∂incoming D y i 0 10) ≤
      3 * ∫ z, V (z.1, z.2.1) ∂incoming D y i 0 10 := by
    rw [← integral_const_mul]
    apply integral_mono_ae (compact_int r j (regularity d h).1)
      ((compact_int r j g).const_mul _)
    filter_upwards [j] with z hz
    exact (a z hz).2
  have m : ∀ z ∈ chamber D y i 0 10, 0 ≤ u.1 z :=
    fun z hz => (n _).trans (a z hz).1
  have k := f.mono fun _ e => e.trans (neg_nonpos.mpr (mul_nonneg l (n _)))
  refine ⟨fun _ w => (p.damped_hits d h m k
    (fun z hz q => (w z hz q).trans (a z hz).1)).trans x, ?_⟩
  refine le_trans ?_ ((p.damped_charge d h m k).trans x)
  rw [← integral_const_mul, ← integral_neg]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg l (n _))
    (regularity d h).2.2.neg
  filter_upwards [f] with z e
  change b * V (z.1, z.2.1) ≤ -u.2.1 z
  linarith only [e]

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
