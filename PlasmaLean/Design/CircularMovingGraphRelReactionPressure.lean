/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionObservable

/-! # Local L_U, Y_U and birth-power estimates for the pressure controller -/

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

variable {p : ℝ≥0∞} (P : Parameters)

/-- Unactivated pressure loss from both fuels, in the controller's units. -/
def lossU (u : Fiber p) := score P lostU u

/-- Unactivated total alpha kinetic power at birth. -/
def birthK (u : Fiber p) := score P bornK u

/-- Unactivated alpha pressure rate, with the direction average taken before
integrating the incident pair. -/
def birthU (u : Fiber p) := score P bornU u

/-- All three physical moments have ceilings on the active window. -/
theorem observables :
    Observable P lostU 400 ∧ Observable P bornK 3900 ∧ Observable P bornU 3900 := by
  obtain ⟨l,k,g⟩ := tests_continuous
  refine ⟨⟨l.measurable,by norm_num,?_⟩,⟨k.measurable,by norm_num,?_⟩,
    ⟨g.measurable,by norm_num,?_⟩⟩
  · intro z e
    obtain ⟨a,b⟩ := (accepted_moments e).1
    exact ⟨le_trans (by norm_num) a,b⟩
  · intro z e
    obtain ⟨a,b⟩ := (accepted_moments e).2.1
    exact ⟨le_trans (by norm_num) a,b⟩
  · intro z e
    obtain ⟨_,a,b⟩ := accepted_moments e
    exact ⟨(mul_nonneg (by norm_num) (le_trans (by norm_num) a.1)).trans b.1,b.2.trans a.2⟩

/-- The pressure controller can use the same inequalities at any spatial
location, including a vacuum or a partially spent distribution. -/
theorem moment_bounds (u : Fiber p) :
    lossU P u ∈ Icc (7.99 * events P u) (400 * events P u) ∧
    birthK P u ∈ Icc (3560 * events P u) (3900 * events P u) ∧
    birthU P u ∈ Icc (3556/3560 * birthK P u) (birthK P u) := by
  obtain ⟨l,k,g⟩ := observables P
  refine ⟨l.interval u (fun _ e => (accepted_moments e).1.1),
    k.interval u (fun _ e => (accepted_moments e).2.1.1),?_,?_⟩
  · simpa only [one_mul,birthK,birthU] using k.compare g u (α := 3556/3560) (β := 1)
      (fun _ e => by rw [one_mul];exact (accepted_moments e).2.2.1)
  · simpa only [one_mul,birthK,birthU] using g.compare k u (α := 1) (β := 1)
      (fun _ e => by rw [one_mul,one_mul];exact (accepted_moments e).2.2.2)

/-- Lower pressure margin appearing in the cooling-switch argument. -/
theorem pressure_margin (u : Fiber p) :
    3556 * events P u ≤ birthU P u ∧
    3156 * events P u ≤ birthU P u - lossU P u ∧
    birthU P u - lossU P u ≤ 3900 * events P u := by
  obtain ⟨l,k,g⟩ := moment_bounds P u
  have r := (events_bound P u).1
  constructor
  · linarith only [k.1,g.1]
  constructor
  · linarith only [k.1,g.1,l.2]
  · linarith only [l.1,g.2,k.2,r]

/-- The explicit ceiling depends only on the two incoming fuel bounds and
the scaled rate, independently of phase, time and the electron cutoff. -/
theorem moment_caps (u : Fiber p) :
    events P u ∈ Icc 0 P.rate ∧ lossU P u ∈ Icc 0 (400 * P.rate) ∧
    birthK P u ∈ Icc 0 (3900 * P.rate) ∧ birthU P u ∈ Icc 0 (3900 * P.rate) := by
  obtain ⟨l,k,g⟩ := observables P
  exact ⟨events_bound P u,l.cap u,k.cap u,g.cap u⟩

/-- Explicit formula for the common rate ceiling. -/
theorem rate_formula :
    P.rate = ‖P.q‖ * 16.9 * (cap.real univ * P.A)^2 := by
  rw [Parameters.rate,Parameters.K,Parameters.mass,pow_two]

variable [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2)

include hp

/-- Global Lipschitz estimate for the unactivated reaction count. -/
theorem events_lip :
    LipschitzWith (P.momentLip p 1) (events P (p := p)) := by
  have e : score P 1 (p := p) = events P := funext (score_one P)
  rw [← e]
  exact (observable_one P).lip hp

/-- Global Lipschitz estimate for fuel pressure loss. -/
theorem lossU_lip :
    LipschitzWith (P.momentLip p 400) (lossU P (p := p)) :=
  (observables P).1.lip hp

/-- Global Lipschitz estimate for the true alpha kinetic power. -/
theorem birthK_lip :
    LipschitzWith (P.momentLip p 3900) (birthK P (p := p)) :=
  (observables P).2.1.lip hp

/-- Global Lipschitz estimate for the true alpha pressure rate. -/
theorem birthU_lip :
    LipschitzWith (P.momentLip p 3900) (birthU P (p := p)) :=
  (observables P).2.2.lip hp

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
