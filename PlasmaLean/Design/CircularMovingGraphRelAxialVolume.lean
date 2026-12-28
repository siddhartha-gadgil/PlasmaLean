/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialRing
public import PlasmaLean.Design.CircularMovingGraphRelToroidalClosed

/-! # Linear growth at every meridian of both physical surfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


def twoRing (κ : ℝ≥0) (ρ : ℝ) :=
  ringCost (2*κ) ρ (SI.light*13) + ringCost (2*(2*κ)) ρ (SI.light*13)

theorem twoRing_nonneg (κ : ℝ≥0) (ρ : ℝ) : 0 ≤ twoRing κ ρ :=
  add_nonneg (ringCost_nonneg ..) (ringCost_nonneg ..)

variable {κ : ℝ≥0} {ρ d φ : ℝ}

/-- The same constant works for all meridians, for all scales above
one and for the entire family of corrected geometries. -/
theorem PolarShape.beam_volume (sh : PolarShape κ ρ v H) (p : 0 < ρ)
    (pd : 1 ≤ d) (f : φ ∈ Icc 0 π) :
    (∫ x in MeteredRun.collar v d (SI.light*13), beam φ (Spatial.back x)) ≤ twoRing κ ρ * d := by
  have ph := mul_nonneg light_pos.le (show (0:ℝ) ≤ 13 by norm_num)
  obtain ⟨l,il,pl,bl,tl⟩ := sh.2.1.estimate v.dom.inner p (fun x hx =>
    (sh.1.axis_floor x (closure_mono v.dom.nested (frontier_subset_closure hx))).le) pd ph f
  obtain ⟨r,ir,pr,br,tr⟩ := sh.2.2.estimate v.dom.outer p (fun x hx =>
    (sh.1.axis_floor x (frontier_subset_closure hx)).le) pd ph f
  let S := MeteredRun.collar v d (SI.light*13)
  have m : MeasurableSet S := (collar_compact v (zero_lt_one.trans_le pd) _).measurableSet
  have b : ∀ᵐ x, S.indicator (fun y => beam φ (Spatial.back y)) x ≤ l x + r x := by
    apply Eventually.of_forall
    intro x
    by_cases e : x ∈ S
    · rw [indicator_of_mem e]
      unfold S MeteredRun.collar at e
      rw [cthickening_union] at e
      rcases e with j|j
      · exact (tl x j).trans (le_add_of_nonneg_right (pr _))
      exact (tr x j).trans (le_add_of_nonneg_left (pl _))
    rw [indicator_of_notMem e]
    exact add_nonneg (pl _) (pr _)
  rw [← integral_indicator m]
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun x =>
    indicator_nonneg (fun y _ => (beam_slow φ).range (Spatial.back y) |>.1) x))
    (il.add ir) b).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add il ir,twoRing,add_mul]
  exact add_le_add bl br

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
