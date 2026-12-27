/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionSlot

/-! # Global Lipschitz bounds for each reaction component -/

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

variable {out : Outcome} {p : ℝ≥0∞} (P : Parameters)

/-- The placed first norm agrees with the scalar difference integral. -/
theorem Outlet.slot_one (o : Outlet out) (hp : (1:ℝ≥0∞) = 1 ∨ (1:ℝ≥0∞) = 2)
    (i : Fin 6) (u v : Fiber 1) :
    ‖o.slot P hp i u - o.slot P hp i v‖ =
      normOne volume (density P out u - density P out v) := by
  rw [fiber_one,← place_one i]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (o.slot P hp i u) (o.slot P hp i v),
    o.slot_ae P hp i u,o.slot_ae P hp i v] with z e a b
  simp only [e,Pi.sub_apply,a,b]

/-- The squared second norm also agrees with the scalar integral. -/
theorem Outlet.slot_two (o : Outlet out) (hp : (2:ℝ≥0∞) = 1 ∨ (2:ℝ≥0∞) = 2)
    (i : Fin 6) (u v : Fiber 2) :
    ‖o.slot P hp i u - o.slot P hp i v‖ ^ 2 =
      ∫ x, (density P out u x - density P out v x)^2 := by
  rw [fiber_two,← place_two i (fun x => density P out u x - density P out v x)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (o.slot P hp i u) (o.slot P hp i v),
    o.slot_ae P hp i u,o.slot_ae P hp i v] with z e a b
  simp only [e,Pi.sub_apply,a,b]
  by_cases h : z.1 = i <;> simp [place,h]

/-- The L² amplitude bound follows from the uniform mass and essential supremum. -/
theorem Outlet.square_bound (o : Outlet out) :
    ∃ B : ℝ, ∀ u : Fiber 2, (∫ x, density P out u x ^ 2) ≤ B := by
  obtain ⟨N,h,b⟩ := o.box P
  refine ⟨N*P.rate,?_⟩
  intro u
  have a := (o.regular P u).2.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (o.mass P u) h)
  rw [normOne,← integral_const_mul]
  refine integral_mono_ae a.sq (a.finite.norm.const_mul _) ?_
  filter_upwards [b u] with x hx
  rw [pow_two,Real.norm_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_right hx.2 hx.1

variable [Fact (1 ≤ p)]

/-- The same placement is Lipschitz for each of the two fiber exponents. -/
theorem Outlet.slot_lip (o : Outlet out) (hp : p = 1 ∨ p = 2) (i : Fin 6) :
    ∃ K : ℝ≥0, LipschitzWith K (o.slot P hp i) := by
  rcases hp with rfl | rfl
  · refine ⟨⟨2 * P.loss,mul_nonneg (by norm_num) P.nonneg.2.2.1⟩,
      LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    rw [dist_eq_norm,dist_eq_norm,o.slot_one]
    exact o.one P u v
  · obtain ⟨K,w,h⟩ := o.two P
    refine ⟨⟨√K,Real.sqrt_nonneg _⟩,LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    rw [dist_eq_norm,dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [o.slot_two,mul_pow,Real.sq_sqrt w]
    exact h u v

/-- Each placed density remains bounded globally in either quotient norm,
even if the input fiber has arbitrarily large norm. -/
theorem Outlet.slot_bound (o : Outlet out) (hp : p = 1 ∨ p = 2) (i : Fin 6) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖o.slot P hp i u‖ ≤ B := by
  rcases hp with rfl | rfl
  · refine ⟨P.rate,P.nonneg.2.2.2,?_⟩
    intro u
    have a := o.slot_one P (Or.inl rfl) i u 0
    rw [o.slot_zero,sub_zero] at a
    rw [a]
    refine le_trans (le_of_eq ?_) (o.mass P u)
    refine integral_congr_ae ?_
    filter_upwards [o.zero P (p := 1)] with x e
    simp [e]
  · obtain ⟨B,h⟩ := o.square_bound P
    refine ⟨√B,Real.sqrt_nonneg _,?_⟩
    intro u
    have a := o.slot_two P (Or.inr rfl) i u 0
    rw [o.slot_zero,sub_zero] at a
    apply Real.le_sqrt_of_sq_le
    rw [a]
    refine le_trans (le_of_eq ?_) (h u)
    refine integral_congr_ae ?_
    filter_upwards [o.zero P (p := 2)] with x e
    simp [e]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
