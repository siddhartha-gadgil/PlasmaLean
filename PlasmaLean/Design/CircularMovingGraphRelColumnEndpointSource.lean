/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnExtractEnvelope

/-! # Uniform bounds for probes of the local physical source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

open Rel.Transfer

variable {P : Parameters} {C L : ℝ} {u : Cell}

/-- On the fixed input box the physical source has a common pointwise
bound even on inactive cells. No sensor appears in the conclusion. -/
theorem raw_amplitude (P : Parameters) (C L : ℝ) (d : Calibrated) (pc : 0 ≤ C) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ u, Kinetic.Packed P C L u →
      ∀ᵐ y ∂Species.μ, ‖rawLaw d P u y‖ ≤ N := by
  let s := Sensors.radial C pc (max L (Collision.A+7000)) (le_max_right _ _)
  obtain ⟨J,_,a⟩ := shifted_box P
  let H := P.loss*C+J+(Sensors.shift P*C+Sensors.growth d P)
  refine ⟨|H|+‖P.loss+Sensors.shift P‖*C,by positivity,?_⟩
  intro u h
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

/-- Uniform bound for an arbitrary smooth probe of the raw source. -/
theorem source_probe_bound (d : Calibrated) (P : Parameters) (C L : ℝ)
    (pc : 0 ≤ C) {f : Species.Momentum → ℝ} (hf : Kinetic.Probe f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ u, Kinetic.Packed P C L u →
      ‖Kinetic.sourceMoment d P f u‖ ≤ N := by
  obtain ⟨R,_,s⟩ := Kinetic.raw_support P C L pc d
  obtain ⟨N,pn,b⟩ := raw_amplitude P C L d pc
  have c : Continuous f := continuous_prod_of_discrete_left.mpr fun i => (hf i).1.continuous
  obtain ⟨A,h⟩ := (CapLocal.slab_compact R).exists_bound_of_continuousOn c.continuousOn
  let j := (CapLocal.slab R).indicator (fun _ => N * |A|)
  have i : Integrable j Species.μ :=
    (integrable_indicator_iff (CapLocal.slab_compact R).measurableSet).mpr
      (integrableOn_const (CapLocal.slab_compact R).measure_lt_top.ne)
  refine ⟨∫ y, j y ∂Species.μ,integral_nonneg (indicator_nonneg
    (fun _ _ => mul_nonneg pn (abs_nonneg _))),?_⟩
  intro u a
  apply norm_integral_le_of_norm_le i
  filter_upwards [b u a,s u a] with y e m
  by_cases o : y ∈ CapLocal.slab R
  · rw [show j y = _ from indicator_of_mem o _,norm_mul]
    exact mul_le_mul e ((h y o).trans (le_abs_self _)) (norm_nonneg _) pn
  rw [show j y = 0 from indicator_of_notMem o _,m (fun d => o ⟨mem_univ _,d⟩),zero_mul,norm_zero]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
