/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularStage
public import PlasmaLean.Design.CircularInterpolation

/-! # Low derivative bounds for a small residual with controlled high derivatives -/

public section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real Schedule

private theorem interpolated_bound {x y C : ℝ} (g : Growth x y) (small : 2*C ≤ x)
    {j : ℕ} (hj : j ≤ 6) :
    3*y^(j+1)*(1/x^64) + C*x^(200+2+j+3)/y^200 ≤ 1/x^53 := by
  have hx := g.pos
  have hy := g.pos'
  have x1 : 1 ≤ x := by linarith [g.big]
  have y1 : 1 ≤ y := by linarith [g.double]
  have seven : 6*y^7 ≤ x^11 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = 36*(y^2)^7 := by ring
      _ ≤ 36*(4*x^3)^7 := by gcongr; exact g.upper
      _ = (36*4^7)*x^21 := by ring
      _ ≤ x*x^21 := mul_le_mul_of_nonneg_right (by linarith [g.large]) (by positivity)
      _ = _ := by ring
  have a : 3*y^(j+1)*(1/x^64) ≤ (1/x^53)/2 := by
    have h : 6*y^(j+1) ≤ x^11 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ y1 (show j+1 ≤ 7 by omega)) (by norm_num : (0:ℝ) ≤ 6)).trans seven
    field_simp
    linarith
  have b : C*x^(200+2+j+3)/y^200 ≤ (1/x^53)/2 := by
    rw [show 1/x^53/2 = 1/(2*x^53) by ring,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (2*C)*x^(200+2+j+3+53) := by ring
      _ ≤ x*x^(200+2+j+3+53) := mul_le_mul_of_nonneg_right small (by positivity)
      _ = x^(1+(200+2+j+3+53)) := by ring
      _ ≤ x^300 := pow_le_pow_right₀ x1 (by omega)
      _ = (x^3)^100 := by ring
      _ ≤ (y^2)^100 := pow_le_pow_left₀ (by positivity) g.lower _
      _ = _ := by ring
  exact (add_le_add a b).trans_eq (add_halves _)

/-- The threshold is fixed before the residual is chosen and works
simultaneously for every derivative of order at most six. -/
theorem low_residual :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {f : ℝ → Plane}, ContDiff ℝ 220 f → Function.Periodic f (2*π) →
      (∀ j : ℕ, j ≤ 220 → ∀ t, ‖iteratedDeriv j f t‖ ≤ (k:ℝ)^(j+3)) →
      (∀ t, ‖f t‖ ≤ 1/(k:ℝ)^64) →
      ∀ j : ℕ, j ≤ 6 → ∀ t, ‖iteratedDeriv j f t‖ ≤ 1/(k:ℝ)^53 := by
  choose C _ h using fun j : Fin 7 => interpolate 200 j.val
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => 2*C i)).bddAbove
  obtain ⟨K,hK⟩ := exists_nat_gt B
  refine ⟨max K (2^64),?_⟩
  intro k hk f cf pf high base j hj t
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hk
  let i : Fin 7 := ⟨j,by omega⟩
  have small : 2*C i ≤ k := (hB (Set.mem_range_self i)).trans
    (hK.le.trans (by exact_mod_cast h₁))
  have le : 200+2+j ≤ 220 := by omega
  have cs : ContDiff ℝ (↑(200+2+j : ℕ)) f := cf.of_le (by exact_mod_cast le)
  have est := h i cs pf (high _ le) base (cutoff k) t
  rw [cutoff_succ] at est
  exact est.trans (interpolated_bound (growth h₂) small hj)

end PlasmaLean.Circular.Construction.Flow.CircleEquation
