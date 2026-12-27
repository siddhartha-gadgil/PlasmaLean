/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCostProduct

/-! # Endpoint and force terms for a translated current test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal

namespace Column

variable {m q : Fin 6 → ℝ} {σ C A L : ℝ} {j : Fin 3} {f : Total}
    {r : Fin 6 → ℝ → ℝ} {χ : Space → ℝ}

/-- Uniform estimates of the multipliers. The dependence on the compact
momentum radius is allowed. The jump step and fields are not parameters. -/
structure MomentBound (m q : Fin 6 → ℝ) (σ : ℝ) (j : Fin 3) (r : Fin 6 → ℝ → ℝ)
    (L A : ℝ) : Prop where
  pm : ∀ i, 0 < m i
  mode : Mode σ j
  nonneg : 0 ≤ A
  smooth : ∀ i, ∀ p ∈ closedBall (0:Space) L,
    ‖weight m q σ j i p‖ ≤ A ∧ ‖fderiv ℝ (weight m q σ j i) p‖ ≤ A
  angular : ∀ i, ∀ p ∈ closedBall (0:Space) L, p ≠ 0 →
    ∀ δ > 0, |AngleTest.operator (weight m q σ j i) p (r i ‖p‖) δ| ≤ A / ‖p‖^2

theorem moment_bound (pm : ∀ i, 0 < m i) (h : Mode σ j) (q : Fin 6 → ℝ)
    (sg : Pulse.Sample.Singular L r) : ∃ A, MomentBound m q σ j r L A := by
  obtain ⟨D,p,d⟩ := weight_bounds pm h q L
  obtain ⟨H,_,k⟩ := weight_operator pm h q sg
  refine ⟨max D H,pm,h,p.trans (le_max_left _ _),fun i x a => ?_,fun i x a v t pt => ?_⟩
  · exact ⟨(d i x a).1.trans (le_max_left _ _),(d i x a).2.trans (le_max_left _ _)⟩
  exact (k i x a v t pt).trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem MomentBound.probe (k : MomentBound m q σ j r L A) (i : Integrable χ)
    (b : ∀ᵐ z ∂Species.ν, ‖f z‖ ≤ C)
    (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0) (t s : ℝ) :
    |Pulse.moment (probeW m q σ j t χ) s f| ≤ (|C| * A * capacity L) * ∫ x, |χ x| := by
  refine smooth_cost i ((σ*(s-t)) • axis) b off k.nonneg ?_
  intro z a
  rw [Pulse.eval,probeW,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (k.smooth _ _ a).1 (abs_nonneg _)

/-- Only the values of the Lorentz fields on the translated spatial
support enter. Derivatives of those fields may diverge with smoothing. -/
theorem MomentBound.force (k : MomentBound m q σ j r L A) (i : Integrable χ)
    (b : Box C f) (off : ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f z = 0)
    {t s F : ℝ} {D H : Flight.Field}
    (l : ∀ x, χ (x - (σ*(s-t)) • axis) ≠ 0 → ‖D.val s x‖ + ‖H.val s x‖ ≤ F) :
    |Pulse.moment (forceW m q D H σ j t χ) s f| ≤
      (|C| * (A * (‖q‖ * |F|)) * capacity L) * ∫ x, |χ x| := by
  have pa := k.nonneg
  refine smooth_cost i ((σ*(s-t)) • axis) (test_box b) off (by positivity) ?_
  intro z a
  rw [Pulse.eval,forceW,norm_mul,Real.norm_eq_abs]
  by_cases n : χ (z.1 - (σ*(s-t)) • axis) = 0
  · simp [n]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (k.smooth _ _ a).2 ?_ (norm_nonneg _) pa)
  rw [Flight.force,norm_smul]
  refine mul_le_mul (norm_le_pi_norm q _) ?_ (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_cross_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (V_bound (k.pm _) _)))).trans
      ((l z.1 n).trans (le_abs_self _)))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
