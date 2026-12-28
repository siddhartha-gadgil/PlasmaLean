/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinSampled

/-! # Spatial segment laws which can be recursively refined -/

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


/-- The label is now suppressed, allowing the same segment code at all
depths and over every parent. -/
abbrev token : Finset Space := {0}
abbrev Code := Piece token
abbrev Stack := Route token

def tag : ↥token := ⟨0,Finset.mem_singleton_self _⟩

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}

def Aligned (v : Space) (δ : ℝ) (u : Code) :=
  ∀ᵐ t ∂volume.restrict (Icc (beginAt u) (endAt u)), ‖deriv (path u) t-v‖ ≤ δ

structure Basic (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ)
    (μ : Measure Code) : Prop where
  finite : IsFiniteMeasure μ
  regular : ContDiff ℝ ∞ h
  positive : ∀ p, 0 ≤ h p
  starts : μ.map left = Splice.starts D y i h
  ends : μ.map right = Splice.ends D y i h
  paths : ∀ᵐ u ∂μ, Trajectory D (beginAt u) (endAt u) (path u)
  strict : ∀ᵐ u ∂μ, beginAt u < endAt u
  active : ∀ t ∈ I, ∀ A : Set Space, MeasurableSet A →
    μ (sight token t A) = Clock.stock D ((y.u i).moment h) t A
  aligned : ∀ v δ, Around i h v δ → ∀ᵐ u ∂μ, Aligned v δ u

def flatten (H : Stack) : Code :=
  (tag,first H,last H,⟨trace H,prefix_continuous H _⟩)

theorem flatten_meas : Measurable flatten := by
  apply measurable_const.prodMk
  apply first_meas.prodMk
  apply last_meas.prodMk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact trace_meas.comp (measurable_const.prodMk measurable_id)

structure Orderly (D : Set Space) (H : Stack) : Prop where
  positive : 0 < Join.length H
  linked : Join.Linked left right H
  motion : ∀ n < Join.length H,
    Trajectory D (beginAt (entry H n)) (endAt (entry H n)) (path (entry H n))
  increases : ∀ n < Join.length H, beginAt (entry H n) < endAt (entry H n)

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
