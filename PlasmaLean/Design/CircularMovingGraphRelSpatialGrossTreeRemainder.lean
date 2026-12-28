/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeProbe

/-! # The final portion of a segment has length at most the response time -/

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
variable {F : Probe} {s r : ℝ}

theorem remainder {a b B ε : ℝ} {f g : ℝ → ℝ}
    (p : a ≤ b) (k : 0 ≤ s) (m : Continuous f) (n : Continuous g)
    (u : ∀ t, ‖f t‖ ≤ B) (w : ∀ t, ‖g t‖ ≤ B) (j : 0 ≤ ε)
    (z : ∀ t, a < t → t+s ≤ b → ‖f t-g t‖ ≤ ε) :
    ‖(∫ t in a..b, f t) - ∫ t in a..b, g t‖ ≤ ε * (b-a) + 2*B*s := by
  let c := max a (b-s)
  have ac : a ≤ c := le_max_left _ _
  have cb : c ≤ b := max_le p (sub_le_self _ k)
  have d : b-c ≤ s := by
    have : b-s ≤ c := le_max_right _ _
    linarith
  have l (x y : ℝ) : IntervalIntegrable (fun t => f t-g t) volume x y :=
    (m.sub n).intervalIntegrable _ _
  have r : ∀ t ∈ Ι a c, ‖f t - g t‖ ≤ ε := by
    rw [uIoc_of_le ac]
    intro t ht
    have e : t ≤ b-s := (le_max_iff.mp ht.2).resolve_left ht.1.not_ge
    exact z t ht.1 (le_sub_iff_add_le.mp e)
  have t : ∀ t ∈ Ι c b, ‖f t - g t‖ ≤ 2*B := by
    intro t _
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (u t) (w t))
  rw [← intervalIntegral.integral_sub (m.intervalIntegrable _ _) (n.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (l a c) (l c b)]
  refine (norm_add_le _ _).trans ((add_le_add
    (intervalIntegral.norm_integral_le_of_norm_le_const r)
    (intervalIntegral.norm_integral_le_of_norm_le_const t)).trans ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr ac),abs_of_nonneg (sub_nonneg.mpr cb)]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right cb _) j)
    (mul_le_mul_of_nonneg_left d (mul_nonneg zero_le_two ((norm_nonneg _).trans (u 0))))

theorem run_at (F : Probe) (s : ℝ) (u : Code) : Continuous (run F s u) :=
  (run_cont F s).comp (continuous_const.prodMk continuous_id)

theorem constant_at (F : Probe) (v : Space) (u : Code) : Continuous (constantSpeed F v u) :=
  (constant_cont F v).comp (continuous_const.prodMk continuous_id)

theorem costBound {f : ℝ → ℝ} (m : Trajectory D (beginAt u) (endAt u) (path u))
    (k : ∀ t, ‖f t‖ ≤ F.bound) :
    ‖∫ t in beginAt u..endAt u, f t‖ ≤ F.bound * 10 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => k t)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr m.order)]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ m.first.1).trans m.last.2) F.b0

theorem Basic.cost_int (q : Basic D y i h μ) (F : Probe) (s : ℝ) : Integrable (cost F s) μ := by
  let := q.finite
  apply Integrable.of_bound (cost_cont F s).measurable.aestronglyMeasurable (F.bound * 10)
  filter_upwards [q.paths] with u b
  exact costBound b (fun _ => F.bounded _)

theorem Basic.frozen_int (q : Basic D y i h μ) (F : Probe) (v : Space) :
    Integrable (frozen F v) μ := by
  let := q.finite
  apply Integrable.of_bound (frozen_cont F v).measurable.aestronglyMeasurable (F.bound * 10)
  filter_upwards [q.paths] with u b
  exact costBound b (fun _ => F.bounded _)

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
