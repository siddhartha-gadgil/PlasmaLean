/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildSpecies
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesSupportMild

/-! # Self-consistent regularized Vlasov–Maxwell evolution for six species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
  {T : ℝ} (p : 0 ≤ T) (D : Field)

variable {F : ℝ → Total → Total} {K : ℝ≥0}
  (b : Gain F K T) {ρ : ℝ} {x₀ : Total} {a : Space} {R : ℝ}

/-- A spatially local gain may change species, direction and kinetic
energy. No charge conservation or positivity is assumed here. -/
def Local (F : ℝ → Total → Total) (T : ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ a : Space, ∀ r : ℝ, ∀ w : Total,
    (∀ᵐ z ∂ν, z.1 ∉ closedBall a r → w z = 0) →
      ∀ᵐ z ∂ν, z.1 ∉ closedBall a r → F t w z = 0

theorem Local.zero (l : Local F T) (t : ℝ) (h : t ∈ Icc 0 T) : F t 0 = 0 := by
  have d := Lp.coeFn_zero ℝ 1 ν
  apply Lp.ext
  filter_upwards [l t h 0 (-1) 0 (d.mono fun _ e _ => e),d] with z j m
  exact (j (fun k => (not_lt_of_ge (dist_nonneg (x := z.1) (y := 0)))
    ((mem_closedBall.mp k).trans_lt (by norm_num)))).trans m.symm

theorem response_bound (hr : 0 ≤ ρ) (l : Local F T)
    (x₀ : Total) (u : History T) (t : Window T) :
    ‖response m q pm k p D b ρ x₀ u t‖ ≤ ‖q‖ * (‖x₀‖ * exp (K*T)) := by
  have d := (kinetic_solves m q pm k p D b ρ x₀ u).size b
    (streams m q pm k p D 1 ENNReal.one_ne_top u) l.zero t.property
  have v : (K - ρ) * t.val ≤ (K:ℝ)*T :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ hr) t.property.1).trans
      (mul_le_mul_of_nonneg_left t.property.2 K.coe_nonneg)
  refine (current_bound m q pm (kinetic m q pm k p D b ρ x₀ u t.val)).trans ?_
  exact mul_le_mul_of_nonneg_left (d.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr v) (norm_nonneg _))) (norm_nonneg _)

theorem response_location (hr : 0 ≤ ρ) (l : Local F T)
    (off : ∀ᵐ z ∂ν, z.1 ∉ closedBall a R → x₀ z = 0) (u : History T) (t : Window T) :
    (∀ᵐ z ∂ν, z.1 ∉ closedBall a (R+t.val) → plasma m q pm k p D b ρ x₀ u t z = 0) ∧
    ∀ᵐ x, x ∉ closedBall a (R+t.val) → response m q pm k p D b ρ x₀ u t x = 0 :=
  mild_support m q pm _ _ a R hr b (fun s h => l s h _ _) off
    (kinetic_solves m q pm k p D b ρ x₀ u) t.property

/-- The smoothed current in Maxwell and the observed fields in the
charged particle flights come from one and the same history. -/
theorem coupled (hr : 0 ≤ ρ) (l : Local F T)
    (off : ∀ᵐ z ∂ν, z.1 ∉ closedBall a R → x₀ z = 0) {u₀ : MaxwellGroup.State} (r : RealState u₀) :
    ∃ u : History T, k.Solution p u₀ (response m q pm k p D b ρ x₀) u ∧
      Solves (flights m q pm k p D 1 u) ρ F x₀ T (kinetic m q pm k p D b ρ x₀ u) := by
  suffices ∃ u, k.Solution p u₀ (response m q pm k p D b ρ x₀) u by
    obtain ⟨u,d⟩ := this
    exact ⟨u,d,kinetic_solves m q pm k p D b ρ x₀ u⟩
  refine k.solve p r _ (fun t x _ y _ => response_causal m q pm k p D b ρ x₀ t x y)
    (response_continuous m q pm k p D b ρ x₀).continuousOn
    (isCompact_closedBall a (R+T)) (M := ‖q‖ * (‖x₀‖ * exp (K*T)) + 1) (by positivity) ?_
  intro u _ t
  refine ⟨current_real m q pm _,(response_bound m q pm k p D b hr l x₀ u t).trans
    (le_add_of_nonneg_right zero_le_one),?_⟩
  filter_upwards [(response_location m q pm k p D b hr l off u t).2] with x h
  exact fun j => h (fun l => j (closedBall_subset_closedBall (add_le_add_right t.property.2 R) l))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
