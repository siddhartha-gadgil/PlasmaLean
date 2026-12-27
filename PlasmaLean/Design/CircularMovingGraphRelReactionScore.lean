/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionConservation

/-! # Lipschitz dependence of bounded reaction moments on both incident distributions -/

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

/-- Conversion factor from the fiber norm to L¹ on either fuel window. -/
def windowFactor (p : ℝ≥0∞) := if p = 1 then (1:ℝ) else √(cap.real univ)

/-- The conversion factor is always nonnegative. -/
theorem windowFactor_nonneg : 0 ≤ windowFactor p := by
  unfold windowFactor
  split <;> positivity

/-- Hölder on the fixed incident cap gives the same estimate in L¹ and L²,
with the square root of the cap volume in the second case. -/
theorem feed_dist (hp : p = 1 ∨ p = 2) (u v : Fiber p) (i : Fin 6) :
    normOne cap (feed P u i - feed P v i) ≤ windowFactor p * ‖u-v‖ := by
  rcases hp with rfl | rfl
  · simpa only [windowFactor,ite_true,one_mul] using feed_one P u v i
  have t (w : Fiber 2) := memLp_of_bounded (feed_box P w i)
    (feed_meas P w i).aestronglyMeasurable (ENNReal.ofReal 2)
  have j := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all cap fun _ => zero_le_one) (ae_of_all cap fun _ => norm_nonneg _)
    (memLp_const (1:ℝ)) ((t u).sub (t v)).norm
  simp only [one_mul,one_pow,Real.rpow_two,Real.norm_eq_abs,sq_abs,
    Pi.sub_apply,integral_const,smul_eq_mul,mul_one,← Real.sqrt_eq_rpow] at j
  rw [windowFactor,ite_eq_right (by norm_num : (2:ℝ≥0∞) ≠ 1)]
  exact j.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt
    (feed_two P u v i)).trans_eq (Real.sqrt_sq (norm_nonneg _))) (Real.sqrt_nonneg _))

/-- Integral of a pair observable against the unactivated local event rate. -/
def score (W : Space × Space → ℝ) (u : Fiber p) :=
  count cap cap (scaledRate P.c P.q * W) (feed P u 0) (feed P u 1)

/-- The observable need only be bounded on active events. -/
theorem score_kernel {W : Space × Space → ℝ} (m : Measurable W)
    {B : ℝ} (b : 0 ≤ B) (h : ∀ z, accepted P.c z ≠ 0 → ‖W z‖ ≤ B) :
    BoundedPair (scaledRate P.c P.q * W) (P.K * B) := by
  have k := scaledRate_bound P.hc P.q
  refine ⟨k.meas.mul m,fun z => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  by_cases e : accepted P.c z = 0
  · simpa only [scaledRate,e,mul_zero,norm_zero,zero_mul] using mul_nonneg P.nonneg.1 b
  exact mul_le_mul (k.bound z) (h z e) (norm_nonneg _) P.nonneg.1

/-- Explicit Lipschitz bound in both fiber spaces. In L¹ the coefficient
is twice the uniform hazard times the maximum size of the observable. -/
theorem score_dist [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) {W : Space × Space → ℝ} (m : Measurable W)
    {B : ℝ} (b : 0 ≤ B) (h : ∀ z, accepted P.c z ≠ 0 → ‖W z‖ ≤ B)
    (u v : Fiber p) : ‖score P W u - score P W v‖ ≤ 2*P.loss*B*windowFactor p * ‖u-v‖ := by
  have i w j := (feed_weight P (p := p) w j).finite
  have k := (score_kernel P m b h).count_lipschitz (i u 0) (i u 1) (i v 0) (i v 1)
  have a := mul_le_mul (feed_dist P hp u v 0) (feed_mass P u 1)
    (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg windowFactor_nonneg (norm_nonneg _))
  have d := mul_le_mul (feed_mass P v 0) (feed_dist P hp u v 1)
    (integral_nonneg fun _ => norm_nonneg _) P.nonneg.2.1
  have j := mul_nonneg P.nonneg.1 b
  refine k.trans ((add_le_add (mul_le_mul_of_nonneg_left a j)
    (mul_le_mul_of_nonneg_left d j)).trans_eq ?_)
  rw [Parameters.loss,Parameters.mass]
  ring

/-- A common Lipschitz constant for any bounded moment. -/
def Parameters.momentLip (p : ℝ≥0∞) (B : ℝ) :=
  Real.toNNReal (2*P.loss*B*windowFactor p)

/-- A global Lipschitz form suitable for composition with the controller. -/
theorem score_lip [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2)
    {W : Space × Space → ℝ} (m : Measurable W) {B : ℝ} (b : 0 ≤ B)
    (h : ∀ z, accepted P.c z ≠ 0 → ‖W z‖ ≤ B) :
    LipschitzWith (P.momentLip p B) (score P W (p := p)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm,Parameters.momentLip,Real.coe_toNNReal _
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.nonneg.2.2.1) b) windowFactor_nonneg)]
  exact score_dist P hp m b h u v

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
