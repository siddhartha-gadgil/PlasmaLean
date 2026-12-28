/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundPlans

/-! # A single survey containing all small positive radii and both tori -/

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


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)
variable {u : Space} {R : ℝ}

structure Fits (u : Space) (R : ℝ) : Prop where
  radius : 0 < R
  closed : closedBall u R ⊆ core d.pair.R d.pair.z
  smaller : volume.real (ball u R) < volume.real (core d.pair.R d.pair.z)

theorem fits : ∃ u : Space, ∃ R : ℝ, d.Fits u R := by
  obtain ⟨u,hu⟩ := d.inhabited
  obtain ⟨R,p,h⟩ := Metric.isOpen_iff.mp d.markers.reg₁.op u hu
  refine ⟨u,R/2,half_pos p,(closedBall_subset_ball (half_lt_self p)).trans h,?_⟩
  apply lt_of_lt_of_le _ (measureReal_mono h d.markers.reg₁.bd.measure_lt_top.ne)
  rw [Gross.ball_volume u (half_pos p).le,Gross.ball_volume u p.le]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (half_lt_self p) (half_pos p).le
    (by norm_num : 3 ≠ 0)) (by positivity)

def RoundMarkers (u : Space) (R Λ : ℝ) (E : Set Space) (U : ℝ → Set Space) : Prop :=
  d.markedCuts Λ E U ∧ Gross.RoundCuts ((SI.light*Λ) • u) (SI.light*Λ*R) E U

theorem round_survey (x : Zone d.a c 1) (y : Zone d.a c 0.9) (a : d.Fits u R) :
    d.Survey x y (d.RoundMarkers u R) := by
  have i := regular_core d.v.dom.inner d.v.dom.ci
  have o := regular_core d.v.dom.outer d.v.dom.co
  have q := i.growth o ⟨_,d.wall.pressure.2.1⟩ d.v.nested
  exact Gross.round_plans d.sharp x y d.markers a.radius
    (ball_subset_closedBall.trans a.closed) a.smaller i o d.v.dom.nested q.2
    d.wall.wall.op d.wall.gap

theorem round_operation (burn : d.RobustBurn) (x : Zone d.a c 1)
    (y : Zone d.a c 0.9) (he : 0 < ε) (a : d.Fits u R) :
    d.RobustOperation x y ε (d.RoundMarkers u R) :=
  d.robust_operation burn he (d.round_survey x y a)

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
