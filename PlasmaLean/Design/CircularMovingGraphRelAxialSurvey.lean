/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowFamily
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySurveyed
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAdaptive
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPreassigned

/-! # Swept profile measurements on the same family as fixed meridians -/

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

open Conduction


namespace Device

variable {τ b : ℝ}


def NeutralProfiles (d : Device τ b) : Prop :=
  ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ), 0 < ε → Stability.Surveyed x y d.v d.H d.W ε d.sharp

theorem NeutralTransport.profiles {d : Device τ b} (j : d.NeutralTransport) : d.NeutralProfiles := by
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (PhaseData.core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  obtain ⟨_,_,_,k⟩ := j 1 zero_lt_one
  obtain ⟨_,bd⟩ := d.cap
  exact fun {_} x y ε he => (k x y ε he).surveyed m bd d.wall d.field_continuous

/-- All positive cuts, using the fine refinement selected once per trace. -/
def NeutralPerformance (d : Device τ b) : Prop :=
  ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ), 0 < ε → Stability.Adaptive x y d.v d.H d.W ε d.sharp

theorem NeutralTransport.performance {d : Device τ b} (j : d.NeutralTransport) : d.NeutralPerformance := by
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (PhaseData.core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  obtain ⟨_,_,_,k⟩ := j 1 zero_lt_one
  obtain ⟨_,bd⟩ := d.cap
  exact fun {_} x y ε he => (k x y ε he).adaptive m bd d.field_continuous

/-- All cuts fixed in advance with the central homogeneous launch condition. -/
def NeutralPreassigned (d : Device τ b) : Prop :=
  ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ), 0 < ε → Stability.Preassigned x y d.v d.H d.W ε d.sharp

theorem NeutralTransport.preassigned {d : Device τ b} (j : d.NeutralTransport) : d.NeutralPreassigned := by
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (PhaseData.core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  obtain ⟨_,_,_,k⟩ := j 1 zero_lt_one
  obtain ⟨_,bd⟩ := d.cap
  exact fun {_} x y ε he => (k x y ε he).preassigned m bd d.wall d.field_continuous

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
