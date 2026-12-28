/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossMarksObstruction

/-! # Conditional kinetic observations along measured drift paths -/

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

namespace Gross.Marks
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action
open Cuts.PhaseMoment

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {L : Cloud} {z : ℝ × Space}
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


/-- The conditional observations add exact momentum marginals. They
leave the spatial drift unchanged. A process for the momentum at
successive times would require additional dynamics. -/
structure Lift (D : Set Space) (ρ S : ℝ → Space → ℝ)
    (J : ℝ → Space → Space) (L : Cloud) (μ : Measure Y)
    (B E : Y → ℝ) (X : Y → ℝ → Space) : Prop where
  law : Law ρ J L
  paths : SpatialLaw D ρ S μ B E X
  current : Matches D J μ X
  action : Sharp D ρ J μ X
  represents : Current.Represents D J μ B E X
  samples : Samples D L μ B E X
  observations : ∀ᵐ y ∂μ, Action.Tracks ρ J (B y) (E y) (X y) ∧
    ∀ᵐ t ∂volume.restrict (Icc (B y) (E y)),
      ObservationAt L (t,X y t) (deriv (X y) t)
  obstruction : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
    0 < stock D ρ t univ → ¬ VelocitySlice D L t μ B E X

def Marked (D : Set Space) (ρ S : ℝ → Space → ℝ) (J : ℝ → Space → Space) (L : Cloud) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
    Lift D ρ S J L μ B E X

theorem Law.lift (k : Law ρ J L) (e : Gross.Action.Data D W A M ρ S J) :
    Marked D ρ S J L := by
  obtain ⟨Y,m,ν,B,E,X,h,r,l,_,v,_,a⟩ := e.superposition
  refine ⟨Y,m,ν,B,E,X,k,h,r,l,v,k.samples h,?_,k.incompatible e h r l⟩
  filter_upwards [a] with y hy
  refine ⟨hy,?_⟩
  filter_upwards [hy.follows] with t ht
  rw [ht.2.deriv]
  exact k.reading ht.1

end Gross.Marks

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
