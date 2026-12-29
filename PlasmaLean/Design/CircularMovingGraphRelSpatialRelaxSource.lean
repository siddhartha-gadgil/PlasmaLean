/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxLocalize
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatDuhamel
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionBalance

/-! # A source bound independent of the phase stop -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Planar RelJump

/-- The shifted gain bounds are uniform in the chosen window, even though
the implementation of the uncut law must enlarge it for each phase stop. -/
theorem source_cap (P : Parameters) (C : ℝ) (d : Calibrated) (pc : 0 ≤ C) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ L u, Kinetic.Packed P C L u →
      ∀ᵐ y ∂Species.μ, ‖rawLaw d P u y‖ ≤ N := by
  obtain ⟨J,_,a⟩ := shifted_box P
  let H := P.loss*C+J+(Sensors.shift P*C+Sensors.growth d P)
  refine ⟨|H|+‖P.loss+Sensors.shift P‖*C,by positivity,?_⟩
  intro L u h
  let s := Sensors.radial C pc (max L (Collision.A+7000)) (le_max_right _ _)
  have i : Box H (combined P (s.theta d) (s.gain d P) 0 u) :=
    (a (r:=1) (Or.inl rfl) (s.theta d) le_rfl 0 h.box).add ((s.term d P 0).box 0 h.box)
  have j : ∀ᵐ y ∂Species.μ, s.v.χ y.2 * u y = u y := by
    filter_upwards [h.support] with y hy
    by_cases l : y.2 ∈ closedBall (0:Space) L
    · exact congrArg (fun r => r*u y) (Window.outer_plateau C pc _ y.2
        ((mem_closedBall_zero_iff.mp l).trans (le_max_left L (Collision.A+7000)))) |>.trans
        (one_mul _)
    simp [hy l]
  have k := combined_eq P (s.theta d) (Sensors.shift P) h.fuel (s.gain d P) 0
  filter_upwards [i,h.box,k,s.law_eq d P 0 h.box,s.raw_eq d P h.box h.fuel rfl j]
    with y q m a b l
  rw [← l,← b,← a]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_of_nonneg q.1]
    exact q.2.trans (le_abs_self _)
  rw [norm_mul,Real.norm_of_nonneg m.1]
  exact mul_le_mul_of_nonneg_left m.2 (norm_nonneg _)

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
