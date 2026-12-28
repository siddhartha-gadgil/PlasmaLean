/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockEvents

/-! # A jointly measurable realization by continuous paths -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {Z : Time → Y → ℝ × Space}


theorem Admitted.timed (h : Admitted D ρ S) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (Z : Time → Y → ℝ × Space),
      Coupled D ρ S μ Z ∧ ∀ y, Timed D (fun t => Z t y) := by
  classical
  obtain ⟨Y,σ,ν,U,q⟩ := h.couple
  obtain ⟨x,hx⟩ := h.1
  let bad := {y | ¬ Timed D (fun t => U t y)}
  let N := toMeasurable ν bad
  have m : MeasurableSet N := measurableSet_toMeasurable _ _
  have k : ν N = 0 := (measure_toMeasurable _).trans (ae_iff.mp q.timed)
  let V (t : Time) := N.piecewise (fun _ => ((0:ℝ),x)) (U t)
  refine ⟨Y,σ,ν,V,⟨h,q.finite,fun t => measurable_const.piecewise m (q.meas t),?_,?_⟩,?_⟩
  · intro y
    by_cases n : y ∈ N
    · simp only [V,piecewise_eq_of_mem _ _ _ n]
      exact constant ⟨launch.property,subset_closure hx⟩
    simp only [V,piecewise_eq_of_notMem _ _ _ n]
    exact q.ordered y
  · intro t
    refine Eq.trans (Measure.map_congr ?_) (q.law t)
    filter_upwards [ae_iff.mpr (show ν {y | ¬ y ∉ N} = 0 by simpa using k)] with y hy
    exact piecewise_eq_of_notMem _ _ _ hy
  intro y
  by_cases n : y ∈ N
  · simp only [V,piecewise_eq_of_mem _ _ _ n]
    exact ⟨constant ⟨launch.property,subset_closure hx⟩,fun _ => ⟨le_max_left _ _,min_le_left _ _⟩⟩
  simp only [V,piecewise_eq_of_notMem _ _ _ n]
  exact of_not_not (fun l => n (subset_toMeasurable ν bad l))

theorem Trajectory.continuous {X : ℝ → Space} (h : Trajectory D a b X) :
    Continuous X := by
  suffices LipschitzWith ⟨SI.light,light_pos.le⟩ X from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq]
  rcases le_total s t with st|ts
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr st)]
    exact h.speed _ _ st
  rw [dist_comm,abs_of_nonneg (sub_nonneg.mpr ts)]
  exact h.speed _ _ ts

theorem Coupled.joint (h : Coupled D ρ S μ Z)
    (k : ∀ y, Timed D (fun t => Z t y)) :
    Measurable (fun p : ℝ × Y => positionAt (fun t => Z t p.2) p.1) :=
  measurable_uncurry_of_continuous_of_measurable
    (u:=fun t y => positionAt (fun u => Z u y) t)
    (fun y => (k y).motion.continuous) (fun t => (h.meas (fit t)).snd)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
