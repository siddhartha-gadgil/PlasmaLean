/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionPressure

/-! # Pressure and kinetic event moments from the physical momentum densities -/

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

variable {p : ℝ≥0∞} (P : Parameters) (u : Fiber p)
    {out : Outcome} {φ : Space → ℝ}

/-- Every continuous lab observable gives an integrable pair observable
and exactly the same rate by either physical density or angular averaging. -/
theorem Outlet.score_eq (o : Outlet out) (c : Continuous φ) :
    Integrable (pairDensity (scaledRate P.c P.q * observe out φ)
      (feed P u 0) (feed P u 1)) (cap.prod cap) ∧
    score P (observe out φ) u = ∫ x, density P out u x * φ x := by
  obtain ⟨R,r⟩ := o.radius
  let s := closedBall (0:Space) R
  have b : MeasurableSet s := measurableSet_closedBall
  obtain ⟨C,g⟩ := (isCompact_closedBall (0:Space) R).exists_bound_of_continuousOn c.continuousOn
  let ψ := s.indicator φ
  have m : Measurable ψ := c.measurable.indicator b
  have k (x : Space) : ‖ψ x‖ ≤ max C 0 := by
    by_cases e : x ∈ s
    · rw [show ψ x = φ x from indicator_of_mem e _]
      exact (g _ e).trans (le_max_left _ _)
    · rw [show ψ x = 0 from indicator_of_notMem e _,norm_zero]
      exact le_max_right _ _
  have e : scaledRate P.c P.q * observe out φ = scaledRate P.c P.q * observe out ψ := by
    ext z
    by_cases h : accepted P.c z = 0
    · simp [scaledRate,h]
    rw [Pi.mul_apply,Pi.mul_apply,observe,observe]
    apply congrArg (scaledRate P.c P.q z * ·)
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    exact (indicator_of_mem (r P.c (z,d) h) φ).symm
  rw [score,e]
  have j := (scaledRate_bound P.hc P.q).test (observe_measurable o.cont m) (observe_bound k)
  refine ⟨j.integrable (feed_weight P u 0).finite (feed_weight P u 1).finite,?_⟩
  rw [← o.test P u m k]
  apply integral_congr_ae
  filter_upwards [o.support P u b (r P.c)] with x h
  by_cases d : x ∈ s
  · rw [show ψ x = φ x from indicator_of_mem d _]
  · rw [h d,zero_mul,zero_mul]

open Collision

/-- Local loss of pressure inventory is the sum of two moments of the
actual removed particle densities. -/
theorem lossU_eq : lossU P u =
    (∫ x, density P takeD u x * pressureTest D x) +
    (∫ x, density P takeT u x * pressureTest T x) := by
  obtain ⟨d,i⟩ := outlet_D.score_eq P u (pressure_cont positive.1)
  obtain ⟨t,j⟩ := outlet_T.score_eq P u (pressure_cont positive.2.1)
  rw [← i,← j,lossU,score,score,score,count,count,count,← integral_add d t]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [pairDensity,observe,takeD,takeT,lostU]
  ring

/-- Birth pressure is the U moment of the actual fast helium gain. -/
theorem birthU_eq :
    birthU P u = ∫ x, density P alpha u x * pressureTest A x :=
  (outlet_alpha.score_eq P u (pressure_cont positive.2.2.1)).2

/-- Birth power is the kinetic moment of the same gain. -/
theorem birthK_eq :
    birthK P u = ∫ x, density P alpha u x * kineticTest A x :=
  (outlet_alpha.score_eq P u (φ := kineticTest A) (by unfold kineticTest Collision.H;fun_prop)).2

/-- The controller tracks the charged pressure observable only. The
escaping neutral is excluded. -/
def chargedU (i : Fin 6) (x : Space) := if i = 5 then 0 else pressureTest (masses i) x

/-- Continuity in the momentum of each species. -/
theorem chargedU_cont (i : Fin 6) : Continuous (chargedU i) := by
  unfold chargedU
  by_cases h : i = 5
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact pressure_cont (masses_pos _)

variable [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) (θ : Activation p) (t : ℝ)

/-- The local reaction term in the charged pressure equation is precisely
the controller's activated difference of the two preactivation rates. -/
theorem activated_pressure :
    (∫ y, activated P hp θ t u y * chargedU y.1 y.2 ∂Flight.Species.μ) =
      θ.value t u * (birthU P u - lossU P u) := by
  rw [integral_prod _ (activated_integrable P u hp θ t chargedU_cont),integral_count,
    birthU_eq,lossU_eq]
  have a (i : Fin 6) := activated_integral P hp θ t u i (chargedU i)
  simp_rw [a]
  simp [Fin.sum_univ_succ,integral_neg,chargedU,Flight.Species.masses,fun x => (net_slots P u x).1,
    fun x => (net_slots P u x).2.1,fun x => (net_slots P u x).2.2.1,
    fun x => (net_slots P u x).2.2.2.1,fun x => (net_slots P u x).2.2.2.2.1]
  ring

/-- The activated physical fast-alpha kinetic power uses the same scalar
activation and the same event data. -/
theorem activated_birthK :
    (∫ x, activated P hp θ t u (4,x) * kineticTest A x) = θ.value t u * birthK P u := by
  rw [activated_integral,birthK_eq]
  simp_rw [fun x => (net_slots P u x).2.2.2.2.1]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
