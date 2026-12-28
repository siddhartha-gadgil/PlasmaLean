/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionEnvelope

/-! # Areas of projected collars -/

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

namespace Sections


variable {κ : ℝ≥0} {ρ d : ℝ}

def areaCost (κ : ℝ≥0) (ρ : ℝ) :=
  faceCost (2*κ) ρ (SI.light*13) + faceCost (2*(2*κ)) ρ (SI.light*13)

theorem areaCost_nonneg (κ : ℝ≥0) (ρ : ℝ) : 0 ≤ areaCost κ ρ :=
  add_nonneg (faceCost_nonneg ..) (faceCost_nonneg ..)

theorem area (sh : PolarShape κ ρ v H) (p : 0 < ρ) (pd : 1 ≤ d) :
    ∃ g : Cone.Tangent → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      (∫ x, g x) ≤ areaCost κ ρ * d ∧
      ∀ x : Cone.Tangent, ∀ s ∈ Ioo (-SI.light) SI.light,
        slice (x,s) ∈ MeteredRun.collar v d (SI.light*13) → 1 ≤ g x := by
  have ph := mul_nonneg light_pos.le (show (0:ℝ) ≤ 13 by norm_num)
  obtain ⟨l,il,pl,bl,tl⟩ := face_bound sh.2.1 v.dom.inner p (fun x hx =>
    (sh.1.axis_floor x (closure_mono v.dom.nested (frontier_subset_closure hx))).le) pd ph
  obtain ⟨r,ir,pr,br,tr⟩ := face_bound sh.2.2 v.dom.outer p (fun x hx =>
    (sh.1.axis_floor x (frontier_subset_closure hx)).le) pd ph
  refine ⟨fun x => l x + r x,il.add ir,fun x => add_nonneg (pl x) (pr x),?_,?_⟩
  · rw [integral_add il ir,areaCost,add_mul]
    exact add_le_add bl br
  intro x s hs m
  rw [MeteredRun.collar,cthickening_union] at m
  rcases m with a|a
  · exact (tl x s hs a).trans (le_add_of_nonneg_right (pr _))
  exact (tr x s hs a).trans (le_add_of_nonneg_left (pl _))

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
