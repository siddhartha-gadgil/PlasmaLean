/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionExact
public import PlasmaLean.Design.CircularMovingGraphRelLaunchZone

/-! # Exact charge conservation of the activated and shifted reactions -/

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

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : Parameters)
    (hp : p = 1 ∨ p = 2) (θ : Activation p) (t : ℝ) (u : Fiber p)

/-- The activation is common to every species and every test of the same
reaction, including the two removed populations. -/
theorem activated_integral (i : Fin 6) (φ : Space → ℝ) :
    (∫ x, activated P hp θ t u (i,x) * φ x) =
      θ.value t u * ∫ x, net P u (i,x) * φ x := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [species_ae (activated_ae P hp θ t u) i] with x e
  rw [e,mul_assoc]

/-- The six signed local counts of the activated physical reaction. -/
theorem activated_counts :
    (∫ x, activated P hp θ t u (0,x)) = -(θ.value t u * events P u) ∧
    (∫ x, activated P hp θ t u (1,x)) = -(θ.value t u * events P u) ∧
    (∫ x, activated P hp θ t u (2,x)) = 0 ∧
    (∫ x, activated P hp θ t u (3,x)) = 0 ∧
    (∫ x, activated P hp θ t u (4,x)) = θ.value t u * events P u ∧
    (∫ x, activated P hp θ t u (5,x)) = θ.value t u * events P u := by
  obtain ⟨a,b,c,d,e,f⟩ := net_counts P u
  have m (i : Fin 6) : (∫ x, activated P hp θ t u (i,x)) =
      θ.value t u * ∫ x, net P u (i,x) := by
    simpa only [mul_one] using activated_integral P hp θ t u i (fun _ => 1)
  simp only [m,a,b,c,d,e,f,mul_neg,mul_zero,and_self]

/-- The signed charge density of an L¹ fiber is integrable. -/
theorem fiber_charge (q : Fin 6 → ℝ) (v : Fiber 1) :
    Integrable (fun y => v y * q y.1) Flight.Species.μ := by
  have i := L1.integrable_coeFn v
  refine (i.norm.mul_const ‖q‖).mono' (i.aestronglyMeasurable.mul
    (((continuous_of_discreteTopology : Continuous q).comp continuous_fst).aestronglyMeasurable)) ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)

variable (h : (1 : ℝ≥0∞) = 1 ∨ (1 : ℝ≥0∞) = 2) (a : Activation 1) (ρ e : ℝ)

/-- No charge is lost or created by the physical collision vector. -/
theorem activated_charge (t : ℝ) (v : Fiber 1) :
    (∫ y, activated P h a t v y * charges e y.1 ∂Flight.Species.μ) = 0 := by
  obtain ⟨d,b,l,s,f,_⟩ := activated_counts P h a t v
  rw [integral_prod _ (fiber_charge _ _),integral_count]
  simp_rw [integral_mul_const]
  simp [Fin.sum_univ_succ,charges,d,b,l,s,f]
  ring

/-- The shift is the only contribution to the right-hand side charge integral. -/
theorem shifted_charged (t : ℝ) (v : Fiber 1) :
    (∫ y, shifted P h a ρ t v y * charges e y.1 ∂Flight.Species.μ) =
      ρ * ∫ y, v y * charges e y.1 ∂Flight.Species.μ := by
  rw [← integral_const_mul,← add_zero (∫ y, ρ * (v y * charges e y.1) ∂Flight.Species.μ),
    ← activated_charge P h a e t v,← integral_add ((fiber_charge _ _).const_mul ρ)
      (fiber_charge _ _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (ρ • v) (activated P h a t v),Lp.coeFn_smul ρ v] with y j k
  rw [shifted,j,Pi.add_apply,k,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
