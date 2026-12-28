/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockDual
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockExtend

/-! # A simultaneous law on all clock times -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


def evaluate (K : Set (ℝ × Space)) (t : Time) : Test →ₗ[ℝ] C(↥(paths K),ℝ) where
  toFun f := f.comp (atTime K t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def read (K : Set (ℝ × Space)) : (Time →₀ Test) →ₗ[ℝ] C(↥(paths K),ℝ) :=
  Finsupp.lsum ℝ (evaluate K)

def expect (m : Family) : (Time →₀ Test) →ₗ[ℝ] ℝ := Finsupp.lsum ℝ m

variable {m : Family}

theorem Ordered.nonnegative (a : Ordered K m) (u : Time →₀ Test) (h : 0 ≤ read K u) :
    0 ≤ expect m u := by
  rw [expect,Finsupp.lsum_apply]
  apply a.dual u.support u
  intro γ
  have e := h γ
  rw [read,Finsupp.lsum_apply,Finsupp.sum] at e
  have j (S : Finset Time) : (∑ i ∈ S, evaluate K i (u i)) γ = ∑ i ∈ S, u i (γ.val i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_apply,ih]
      rfl
  change 0 ≤ (∑ i ∈ u.support, evaluate K i (u i)) γ at e
  rwa [j] at e

def launch : Time := ⟨0,by norm_num [I]⟩
def finish : Time := ⟨10,by norm_num [I]⟩

theorem one (K : Set (ℝ × Space)) (r : ℝ) :
    ∃ u : Time →₀ Test, ∀ γ, read K u γ = r := by
  refine ⟨Finsupp.single launch (ContinuousMap.const _ r),fun _ => ?_⟩
  rw [read,Finsupp.lsum_single]
  rfl

/-- One finite law simultaneously realizes every time slice. The
order holds for all times on each history. No temporal measurability
assumption on the given linear functionals is needed. -/
theorem Ordered.represent (a : Ordered K m) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (Z : Time → Y → ℝ × Space),
      IsFiniteMeasure μ ∧ (∀ t, Measurable (Z t)) ∧
      (∀ y, (fun t => Z t y) ∈ paths K) ∧
      ∀ t (f : Test), (∫ y, f (Z t y) ∂μ) = m t f := by
  let : CompactSpace ↥(paths K) := isCompact_iff_compactSpace.mp (compact_paths a.compact)
  let : MeasurableSpace ↥(paths K) := borel _
  let : BorelSpace ↥(paths K) := ⟨rfl⟩
  obtain ⟨μ,k,h⟩ := Clock.represent (read K) (expect m) a.nonnegative (one K)
  refine ⟨↥(paths K),borel _,μ,fun t => atTime K t,k,fun t => (atTime K t).continuous.measurable,
    fun y => y.property,?_⟩
  intro t f
  have w := h (Finsupp.single t f)
  rw [read,expect,Finsupp.lsum_single,Finsupp.lsum_single] at w
  exact w

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
