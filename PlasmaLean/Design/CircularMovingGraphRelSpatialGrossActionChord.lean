/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionPower

/-! # Squared speeds of finite displacements on the observed histories -/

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

def chord (X : Y → ℝ → Space) (s t : ℝ) (y : Y) :=
  barycentre (t-s) (X y t - X y s)

theorem displacement_bound (h : SpatialLaw D ρ S μ B E X) (st : s ≤ t) (y : Y) :
    ‖X y t - X y s‖ ≤ SI.light*(t-s) := by
  rw [← dist_eq_norm,dist_comm]
  exact (h.motion y).speed _ _ st

theorem chord_bound (h : SpatialLaw D ρ S μ B E X) (st : s ≤ t) (y : Y) :
    ‖chord X s t y‖ ≤ SI.light :=
  (causal_factor (displacement_bound h st y)).2

theorem chord_int (h : SpatialLaw D ρ S μ B E X) (st : s ≤ t) :
    Integrable (fun y => ‖chord X s t y‖^2) μ := by
  let := h.finite
  have m : Measurable (chord X s t) :=
    ((slice_meas h t).sub (slice_meas h s)).const_smul ((t-s)⁻¹)
  refine (integrable_const (SI.light^2)).mono' (m.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (chord_bound h st y) 2

theorem residual_int {Z : Time → Y → ℝ × Space} (q : Coupled D ρ S μ Z)
    (a b : Time) (ab : a ≤ b) : Integrable (fun y => residual (Z b y-Z a y)) μ := by
  let := q.finite
  have m := residual_continuous.measurable.comp ((q.meas b).sub (q.meas a))
  apply (integrable_const (SI.light^2*10)).mono' m.aestronglyMeasurable
  filter_upwards [q.timed] with y hy
  have g : Before (Z a y) (Z b y) := hy.chain.2 a b ab
  change ‖residual (Z b y-Z a y)‖ ≤ _
  have p : ‖(Z b y).2-(Z a y).2‖ ≤ SI.light*((Z b y).1-(Z a y).1) := by
    rw [← dist_eq_norm,dist_comm]
    exact g
  have k : (Z b y).1-(Z a y).1 ≤ 10 := sub_le_self _ (hy.chain.1 a).1.1 |>.trans
    (hy.chain.1 b).1.2
  rw [Real.norm_eq_abs,abs_of_nonpos (before_nonpos g)]
  change -residual ((Z b y).1-(Z a y).1,(Z b y).2-(Z a y).2) ≤ _
  rw [residual_exact p]
  linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg SI.light),
    mul_nonneg (sq_nonneg ‖barycentre ((Z b y).1-(Z a y).1) ((Z b y).2-(Z a y).2)‖) (causal_mass p)]

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
