/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCluster

/-! # The limiting law inherits all coarse estimates and both endpoints -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}

theorem clipped_cont {f : Code → ℝ} (m : Continuous f) (B : ℝ) :
    Continuous (fun u => max (-B) (min B (f u))) :=
  continuous_const.max (continuous_const.min m)

theorem clipped_bound {f : Code → ℝ} {B : ℝ} (b : 0 ≤ B) (u : Code) :
    ‖max (-B) (min B (f u))‖ ≤ B := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (neg_le_self b) (min_le_left _ _)⟩

theorem clip_cost {F : Probe} {s : ℝ}
    (p : ∀ᵐ u ∂μ, Trajectory D (beginAt u) (endAt u) (path u)) :
    (∫ u, max (-(F.bound*10)) (min (F.bound*10) (cost F s u)) ∂μ) = expect F s μ := by
  apply integral_congr_ae
  filter_upwards [p] with u b
  have z : ‖cost F s u‖ ≤ F.bound*10 := costBound b (fun _ => F.bounded _)
  rw [Real.norm_eq_abs,abs_le] at z
  rw [min_eq_right z.2,max_eq_right z.1]

theorem Sequence.converges (p : Sequence a D y i h N L Q) (F : Probe) (s : ℝ) :
    Tendsto (fun n => expect F s (N n)) L (𝓝 (expect F s Q)) := by
  have z := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le _
    (clipped_cont (cost_cont F s) (F.bound*10))
    (clipped_bound (mul_nonneg F.b0 (by norm_num))) p.limit
  rw [clip_cost p.causal] at z
  exact z.congr' (Eventually.of_forall fun n => clip_cost (p.prepared n).paths)

variable [L.NeBot]

theorem Sequence.all (p : Sequence a D y i h N L Q) (k : ℕ) :
    Response D y i h Q (a.radius k) (budget a D y i k 0 h) := by
  intro F s e
  apply le_of_tendsto ((p.converges F s).sub_const _).norm
  filter_upwards [p.grows (eventually_gt_atTop k)] with n hn
  simpa only [Nat.zero_add] using (p.prepared n).estimates k hn F s e

theorem Sequence.map (p : Sequence a D y i h N L Q)
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space (FiniteMeasure X)] {f : Code → X} {ν : Measure X}
    (m : Continuous f) (e : ∀ n, (N n : Measure Code).map f = ν) :
    (Q : Measure Code).map f = ν := by
  have l := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ p.limit m
  have k : (fun n => (N n).map f) = fun _ => (N 0).map f := by
    ext1 n
    exact FiniteMeasure.toMeasure_injective ((e n).trans (e 0).symm)
  rw [k] at l
  have b : Q.map f = (N 0).map f := tendsto_nhds_unique l tendsto_const_nhds
  rw [← FiniteMeasure.toMeasure_map,b,FiniteMeasure.toMeasure_map,e]

theorem Sequence.starts (p : Sequence a D y i h N L Q) :
    (Q : Measure Code).map Splice.left = Splice.starts D y i h :=
  p.map left_cont fun n => (p.prepared n).starts

theorem Sequence.ends (p : Sequence a D y i h N L Q) :
    (Q : Measure Code).map Splice.right = Splice.ends D y i h :=
  p.map right_cont fun n => (p.prepared n).ends

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
