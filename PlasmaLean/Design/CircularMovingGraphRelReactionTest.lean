/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionMoment

/-! # Weak testing against six continuous momentum observables -/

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
    {φ : Fin 6 → Space → ℝ}

/-- A species-dependent continuous test is integrable against the signed
reaction density, without a moment assumption on the incident fiber. -/
theorem net_integrable (c : ∀ i, Continuous (φ i)) :
    Integrable (fun y => net P u y * φ y.1 y.2) Flight.Species.μ := by
  have d (i : Fin 6) : Measurable (fun x => net P u (i,x)) := by
    have b (j : Fin 6) (f : Space → ℝ) (mf : Measurable f) :
        Measurable (fun x => place j f (i,x)) := by
      by_cases h : i = j
      · simpa only [place,ite_eq_left h] using mf
      · simp only [place,ite_eq_right h]
        exact measurable_const
    exact ((b 4 _ (outlet_alpha.regular P u).2.2.meas).add
      (b 5 _ (outlet_neutron.regular P u).2.2.meas)).sub
        ((b 0 _ (outlet_D.regular P u).2.2.meas).add (b 1 _ (outlet_T.regular P u).2.2.meas))
  have m : Measurable (fun y : Flight.Species.Momentum => net P u y * φ y.1 y.2) :=
    measurable_from_prod_countable_right (fun i => (d i).mul (c i).measurable)
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun i => ?_,integrable_count_iff.mpr (hasSum_fintype _).summable⟩
  fin_cases i
  · change Integrable (fun x => net P u (0,x) * φ 0 x)
    simp_rw [fun x => (net_slots P u x).1,neg_mul]
    exact (outlet_D.moment P u (c 0)).neg
  · change Integrable (fun x => net P u (1,x) * φ 1 x)
    simp_rw [fun x => (net_slots P u x).2.1,neg_mul]
    exact (outlet_T.moment P u (c 1)).neg
  · change Integrable (fun x => net P u (2,x) * φ 2 x)
    simp [fun x => (net_slots P u x).2.2.1]
  · change Integrable (fun x => net P u (3,x) * φ 3 x)
    simp [fun x => (net_slots P u x).2.2.2.1]
  · change Integrable (fun x => net P u (4,x) * φ 4 x)
    simp_rw [fun x => (net_slots P u x).2.2.2.2.1]
    exact outlet_alpha.moment P u (c 4)
  · change Integrable (fun x => net P u (5,x) * φ 5 x)
    simp_rw [fun x => (net_slots P u x).2.2.2.2.2]
    exact outlet_neutron.moment P u (c 5)

/-- The change of a six-species test in a single physical event. -/
def increment (φ : Fin 6 → Space → ℝ) (y : Draw) :=
  φ 4 (alpha y.1 y.2) + φ 5 (neutron y.1 y.2) - (φ 0 y.1.1 + φ 1 y.1.2)

/-- Exact distributional reaction formula on the common draw space. -/
theorem net_test (c : ∀ i, Continuous (φ i)) :
    (∫ y, net P u y * φ y.1 y.2 ∂Flight.Species.μ) =
      ∫ y, increment φ y * weight P u y ∂draws.restrict (active P.c) := by
  rw [integral_prod _ (net_integrable P u c),integral_count]
  have a := outlet_alpha.sample P u (c 4)
  have n := outlet_neutron.sample P u (c 5)
  have d := outlet_D.sample P u (c 0)
  have b := outlet_T.sample P u (c 1)
  unfold takeD at d
  unfold takeT at b
  simp only [increment,sub_mul,add_mul]
  have h := integral_sub (a.add n) (d.add b)
  simp only [Pi.add_apply] at h
  rw [h,integral_add a n,integral_add d b]
  simp [Fin.sum_univ_succ,integral_neg,fun x => (net_slots P u x).1,fun x => (net_slots P u x).2.1,
    fun x => (net_slots P u x).2.2.1,fun x => (net_slots P u x).2.2.2.1,
    fun x => (net_slots P u x).2.2.2.2.1,fun x => (net_slots P u x).2.2.2.2.2,
    outlet_alpha.evaluate P u (c 4).measurable,outlet_neutron.evaluate P u (c 5).measurable,
    outlet_D.evaluate P u (c 0).measurable,outlet_T.evaluate P u (c 1).measurable]
  unfold takeD takeT
  ring

variable [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) (θ : Activation p) (t : ℝ)

/-- Weak moments of the activated reaction vector are genuine integrals. -/
theorem activated_integrable (c : ∀ i, Continuous (φ i)) :
    Integrable (fun y => activated P hp θ t u y * φ y.1 y.2) Flight.Species.μ := by
  refine ((net_integrable P u c).const_mul (θ.value t u)).congr ?_
  filter_upwards [activated_ae P hp θ t u] with y h
  simp only [h,mul_assoc]

/-- Every continuous observable with a fixed increment per event obeys
its exact weak balance law, including energy, momentum and charge. -/
theorem activated_balance (c : ∀ i, Continuous (φ i)) {k : ℝ}
    (h : ∀ y ∈ active P.c, increment φ y = k) :
    (∫ y, activated P hp θ t u y * φ y.1 y.2 ∂Flight.Species.μ) =
      k * (θ.value t u * events P u) := by
  have e : (∫ y, activated P hp θ t u y * φ y.1 y.2 ∂Flight.Species.μ) =
      θ.value t u * ∫ y, net P u y * φ y.1 y.2 ∂Flight.Species.μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [activated_ae P hp θ t u] with y e
    rw [e,mul_assoc]
  rw [e,net_test P u c,events_eq,mul_left_comm k,← integral_const_mul k]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (active_measurable P.c)] with y d
  rw [h y d]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
