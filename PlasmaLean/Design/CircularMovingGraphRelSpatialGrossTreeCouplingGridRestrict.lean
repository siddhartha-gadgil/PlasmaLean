/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridRead

/-! # Restriction of a single occupation measure to each scheduled interval -/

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
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}

/-- A laboratory time window in the joint history and occupation space. -/
def during (r s : ℝ) : Set Marked := {z | z.2.1 ∈ Ioc r s}

/-- Every deterministic laboratory window is Borel. -/
theorem measurable_during (r s : ℝ) : MeasurableSet (during r s) :=
  (measurable_fst.comp measurable_snd) measurableSet_Ioc

/-- The joint occupation associated to a readout schedule. -/
def sheet (F : Finset Stamp) (H : Measure (ℕ → State)) (L : ℕ → Kernel State State)
    (n m : ℕ) := (between H L n m).map (readMark F)

/-- Restriction discards a measure supported outside the window. -/
theorem during_zero (h : ∀ᵐ z ∂Q, z.2.1 ∉ Ioc r s) : Q.restrict (during r s) = 0 :=
  Measure.restrict_eq_zero.mpr (by simpa [during] using ae_iff.mp h)

namespace Grid
variable (p : Grid D y i τ H K L)
include p

/-- Each sheet has the prescribed measured second marginal. -/
theorem sheet_second (F : Finset Stamp) (h : n ≤ m) :
    (sheet F H L n m).map Prod.snd = occupied D y i (τ n) (τ m) := by
  rw [sheet,readMark_second,p.between_second h]

/-- The time coordinate is in the open window almost everywhere. -/
theorem sheet_time (F : Finset Stamp) (h : n ≤ m) :
    ∀ᵐ z ∂sheet F H L n m, z.2.1 ∈ Ioo (τ n) (τ m) := by
  have e : ∀ᵐ z ∂(sheet F H L n m).map Prod.snd, z.1 ∈ Ioo (τ n) (τ m) := by
    rw [p.sheet_second F h]
    exact weighted_open (p.step n).regular y i _ _ _
  exact ae_of_ae_map measurable_snd.aemeasurable e

/-- One joint occupation measure for the full schedule suffices for
all of its subintervals. Only the time of the mark needs to be read. -/
theorem restrict_sheet (F : Finset Stamp) {j k : ℕ} (e : j ≤ n) (h : n ≤ m) (f : m ≤ k) :
    (sheet F H L j k).restrict (during (τ n) (τ m)) = sheet F H L n m := by
  have a : (sheet F H L j n).restrict (during (τ n) (τ m)) = 0 := by
    apply during_zero
    filter_upwards [p.sheet_time F e] with z hz
    exact fun H => hz.2.not_ge H.1.le
  have b : (sheet F H L m k).restrict (during (τ n) (τ m)) = 0 := by
    apply during_zero
    filter_upwards [p.sheet_time F f] with z hz
    exact fun H => hz.1.not_ge H.2
  have c : ∀ᵐ z ∂sheet F H L n m, z ∈ during (τ n) (τ m) := by
    filter_upwards [p.sheet_time F h] with z hz
    exact ⟨hz.1,hz.2.le⟩
  have split : sheet F H L j k =
      sheet F H L j n + sheet F H L n m + sheet F H L m k := by
    unfold sheet
    rw [← between_add H L (e.trans h) f,← between_add H L e h,
      Measure.map_add _ _ (readMark_cont F).measurable,
      Measure.map_add _ _ (readMark_cont F).measurable]
  rw [split,Measure.restrict_add,Measure.restrict_add,a,b,
    Measure.restrict_eq_self_of_ae_mem c,zero_add,add_zero]

end Grid

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
