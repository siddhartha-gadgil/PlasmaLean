/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionReach

/-! # Continuous observables of the four local momentum distributions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {p : ℝ≥0∞} (P : Parameters) {out : Outcome} (u : Fiber p)

/-- The common event weight, before multiplying by the local activation. -/
def weight (y : Draw) :=
  pairDensity (scaledRate P.c P.q) (feed P u 0) (feed P u 1) y.1

/-- The possibly unbounded continuous observable is absolutely integrable
against the physical density, by compactness of the active image. -/
theorem Outlet.moment (o : Outlet out) {φ : Space → ℝ} (c : Continuous φ) :
    Integrable (fun x => density P out u x * φ x) := by
  obtain ⟨R,r⟩ := o.radius
  obtain ⟨C,f⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn c.continuousOn
  have i := (o.regular P u).2.2.finite
  refine (i.norm.mul_const C).mono' (i.aestronglyMeasurable.mul c.aestronglyMeasurable) ?_
  filter_upwards [o.support P u measurableSet_closedBall (r P.c)] with x h
  by_cases d : x ∈ closedBall (0:Space) R
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f _ d) (norm_nonneg _)
  · simp [h d]

/-- The corresponding observable in draw coordinates is also integrable. -/
theorem Outlet.sample (o : Outlet out) {φ : Space → ℝ} (c : Continuous φ) :
    Integrable (fun y : Draw => φ (out y.1 y.2) * weight P u y)
      (draws.restrict (active P.c)) := by
  obtain ⟨R,r⟩ := o.radius
  obtain ⟨C,f⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn c.continuousOn
  exact (event P u).finite.bdd_mul (c.comp o.cont).aestronglyMeasurable
    ((ae_restrict_mem (active_measurable P.c)).mono fun y h => f _ (r _ y h))

/-- Exact test identity on the common draw space for every measurable test. -/
theorem Outlet.evaluate (o : Outlet out) {φ : Space → ℝ} (m : Measurable φ) :
    (∫ x, density P out u x * φ x) =
      ∫ y : Draw, φ (out y.1 y.2) * weight P u y ∂draws.restrict (active P.c) := by
  obtain ⟨i,a,_⟩ := o.regular P u
  have b := event P u
  rw [density,birth_test a,law,gain_active,Emitter.cloud_test o.cont.measurable b.meas b.nonneg m]
  rfl

/-- Total event count as an integral on the same active domain. -/
theorem events_eq : events P u = ∫ y, weight P u y ∂draws.restrict (active P.c) := by
  have h := outlet_D.evaluate P u (φ := fun _ => 1) measurable_const
  simpa only [events,mul_one,one_mul,outlet_D.integral] using h

/-- A uniform ceiling for the accepted event rate. -/
theorem events_bound : events P u ∈ Icc 0 P.rate := by
  have i := (outlet_D.regular P u).2.2
  rw [events,← outlet_D.integral P u]
  exact ⟨integral_nonneg_of_ae i.nonneg,
    (integral_mono i.finite i.finite.norm (fun _ => le_abs_self _)).trans (outlet_D.mass P u)⟩

/-- The activated event rate respects the same bound. -/
theorem rate_bound [Fact (1 ≤ p)] (θ : Activation p) (t : ℝ) :
    θ.value t u * events P u ∈ Icc 0 P.rate := by
  obtain ⟨a,b⟩ := events_bound P u
  exact ⟨mul_nonneg (θ.bound t u).1 a,
    (mul_le_of_le_one_left a (θ.bound t u).2).trans b⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
