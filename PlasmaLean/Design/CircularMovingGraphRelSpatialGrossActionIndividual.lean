/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionLifetime

/-! # The prescribed barycentric drift on individual lifetimes -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)

/-- During the lifetime the path solves the drift equation. The
density in the quotient is positive at almost every such instant.
All subintervals share the same absolutely continuous representative. -/
structure Tracks (ρ : ℝ → Space → ℝ) (J : ℝ → Space → Space)
    (a b : ℝ) (u : ℝ → Space) : Prop where
  strict : a < b
  follows : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < ρ t (u t) ∧
    HasDerivAt u (bulk ρ J (t,u t)) t
  integrates : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
    IntervalIntegrable (fun v => bulk ρ J (v,u v)) volume s t ∧
      u t - u s = ∫ v in s..t, bulk ρ J (v,u v)

theorem tracks_of_velocity {u : ℝ → Space} (m : Trajectory D a b u) (ab : a < b)
    (k : ∀ᵐ t ∂volume.restrict (Icc a b), 0 < ρ t (u t) ∧ deriv u t = bulk ρ J (t,u t)) :
    Tracks ρ J a b u := by
  refine ⟨ab,?_,?_⟩
  · filter_upwards [k,ae_restrict_of_ae
      ((Current.lipschitz m).ae_differentiableAt (μ:=volume))] with t ht d
    exact ⟨ht.1,ht.2 ▸ d.hasDerivAt⟩
  intro s hs t ht st
  have ac : AbsolutelyContinuousOnInterval u s t :=
    (Current.lipschitz m).lipschitzOnWith.absolutelyContinuousOnInterval
  have q : deriv u =ᵐ[volume.restrict (Ioc s t)] (fun v => bulk ρ J (v,u v)) :=
    ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)) (k.mono fun _ w => w.2)
  constructor
  · rw [intervalIntegrable_iff,uIoc_of_le st]
    exact ac.intervalIntegrable_deriv_of_finiteDimensional.1.congr q
  rw [← ac.integral_deriv_eq_sub_of_finiteDimensional,
    intervalIntegral.integral_of_le st,intervalIntegral.integral_of_le st]
  exact integral_congr_ae q

theorem Data.individual (e : Data D W A M ρ S J) (h : SpatialLaw D ρ S μ B E X)
    (r : Matches D J μ X) (l : Sharp D ρ J μ X) :
    ∀ᵐ y ∂μ, Tracks ρ J (B y) (E y) (X y) := by
  have a := measurableSet_lt (measurable_const (a:=(0:ℝ)))
    (e.density.comp (observedAt_meas h))
  have b := measurableSet_eq_fun (velocity h) (e.bulk_meas.comp (observedAt_meas h))
  have g := in_lifetime h (a.inter b) ((e.positive h).and (e.rigid h r l))
  filter_upwards [g,h.duration] with y hy u
  exact tracks_of_velocity (h.motion y) u hy

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
