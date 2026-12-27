/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeSpecies
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulusProduct
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationSmooth

/-! # Smooth local averaging in the normal and momentum directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {a b : ℝ}

def atCenter {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] (a : ℝ) (x y : X) := bump a (x-y)

section

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X]

theorem center_smooth (a : ℝ) (x : X) : ContDiff ℝ ∞ (atCenter a x) :=
  (bump_smooth a).comp (contDiff_const.sub contDiff_id)

theorem center_compact (p : 0 < a) (x : X) : HasCompactSupport (atCenter a x) := by
  refine HasCompactSupport.intro (isCompact_closedBall x a) ?_
  intro y hy
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
  exact bump_off p (le_of_not_ge hy)

theorem center_action (a : ℝ) (x y u : X) :
    fderiv ℝ (atCenter a x) y u = -fderiv ℝ (bump a) (x-y) u := by
  have e := (((bump_smooth a).differentiable (by simp) _).hasFDerivAt).comp y
    ((hasFDerivAt_id (𝕜:=ℝ) y).const_sub x)
  change fderiv ℝ (bump a ∘ (fun z => x-id z)) y u = _
  rw [e.fderiv]
  simp

end

theorem center_deriv (a x y : ℝ) : deriv (atCenter a x) y = -deriv (bump a) (x-y) := by
  exact center_action a x y 1

theorem center_lap (b : ℝ) (p q : Space) :
    AngleTest.lap (atCenter b p) q = AngleTest.lap (fun x => bump b (x-q)) p :=
  lap_sub (fun _ _ => bump_radial b) p q

theorem center_probe (p : 0 < b) (x : Space) (i : Fin 6) :
    Kinetic.Probe (place i (atCenter b x)) :=
  probe_place i (center_smooth _ _) (center_compact p _)

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
