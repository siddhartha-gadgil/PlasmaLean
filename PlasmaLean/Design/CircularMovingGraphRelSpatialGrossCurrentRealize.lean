/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentPriced

/-! # A common full-measure family in the current realization -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {Z : Time → Y → ℝ × Space}


/-- Keep the original probability space and all its observations.
Alter only a single null set so that every remaining trajectory
satisfies the lifetime and speed conditions everywhere. -/
theorem correct (q : Coupled D ρ S μ Z) :
    ∃ V, Coupled D ρ S μ V ∧
      (∀ y, Timed D (fun t => V t y)) ∧ ∀ᵐ y ∂μ, ∀ t, V t y = Z t y := by
  classical
  obtain ⟨x,hx⟩ := q.accepted.1
  let bad := {y | ¬ Timed D (fun t => Z t y)}
  let N := toMeasurable μ bad
  have m : MeasurableSet N := measurableSet_toMeasurable _ _
  have k : μ N = 0 := (measure_toMeasurable _).trans (ae_iff.mp q.timed)
  let V (t : Time) := N.piecewise (fun _ => ((0:ℝ),x)) (Z t)
  have eq : ∀ᵐ y ∂μ, ∀ t, V t y = Z t y := by
    filter_upwards [ae_iff.mpr (show μ {y | ¬ y ∉ N} = 0 by simpa using k)] with y hy t
    exact piecewise_eq_of_notMem _ _ _ hy
  have a (y : Y) : Timed D (fun t => V t y) := by
    by_cases n : y ∈ N
    · simp only [V,piecewise_eq_of_mem _ _ _ n]
      exact ⟨constant ⟨Clock.launch.property,subset_closure hx⟩,
        fun _ => ⟨le_max_left _ _,min_le_left _ _⟩⟩
    simp only [V,piecewise_eq_of_notMem _ _ _ n]
    exact of_not_not (fun l => n (subset_toMeasurable μ bad l))
  exact ⟨V,⟨q.accepted,q.finite,fun t => measurable_const.piecewise m (q.meas t),
    fun y => (a y).chain,fun t => (Measure.map_congr (eq.mono fun _ h => h t)).trans (q.law t)⟩,a,eq⟩

theorem spatial (q : Coupled D ρ S μ Z) (k : ∀ y, Timed D (fun t => Z t y)) :
    SpatialLaw D ρ S μ (fun y => (Z Clock.launch y).1) (fun y => (Z finish y).1)
      (fun y => positionAt (fun t => Z t y)) := by
  refine ⟨q.accepted,q.finite,(q.meas Clock.launch).fst,(q.meas finish).fst,
    q.joint k,fun y => (k y).motion,?_,?_,fun t ht _ m => q.active ⟨t,ht⟩ m⟩
  · refine Eq.trans (Measure.map_congr ?_) ((q.law Clock.launch).trans (total_start D ρ S))
    exact ae_of_all _ fun y => Prod.ext rfl ((k y).waiting _ le_rfl)
  refine Eq.trans (Measure.map_congr ?_) ((q.law finish).trans (total_end D ρ S))
  exact ae_of_all _ fun y => Prod.ext rfl ((k y).removed _ le_rfl)

theorem square_bound {γ : Time → ℝ × Space} (h : Timed D γ) (i : Leg) :
    square i.field (γ i.a) (γ i.b) ≤ i.field.L * (SI.light*(i.b.val-i.a.val))^2 := by
  have n := Before.time (h.chain.2 _ _ i.order)
  apply mul_le_mul_of_nonneg_left _ i.field.pos
  apply pow_le_pow_left₀ (mul_nonneg light_pos.le (sub_nonneg.mpr n)) _ 2
  apply mul_le_mul_of_nonneg_left _ light_pos.le
  rw [h.clock i.b,h.clock i.a]
  exact middle_step _ _ i.order

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
