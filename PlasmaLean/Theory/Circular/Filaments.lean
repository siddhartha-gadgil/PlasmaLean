/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Coil
public import PlasmaLean.Theory.Fields.CoilPerturbation

/-!
# A two-layer field approximation in the actual Biot–Savart model

Uniform clearance and label Lipschitz bounds on positions and tangents
give a common response constant for the entire observation set.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Coil
open Fields MeasureTheory Set Real

/-- A closed family parametrized on [0,1] for each real label.
All inequalities are uniform, including those in the observation point. -/
structure Layer (K : Set Space) where
  curve : ℝ → ℝ → Space
  d : ℝ
  V : ℝ
  P : ℝ
  T : ℝ
  hd : 0 < d
  hv : 0 ≤ V
  hp : 0 ≤ P
  ht : 0 ≤ T
  smooth : ∀ u, ContDiff ℝ 1 (curve u)
  closed : ∀ u, curve u 0 = curve u 1
  sep : ∀ x ∈ K, ∀ u, ∀ t ∈ uIoc (0:ℝ) 1, 2*d ≤ ‖x-curve u t‖
  speed : ∀ u, ∀ t ∈ uIoc (0:ℝ) 1, ‖deriv (curve u) t‖ ≤ V
  pos : ∀ u v, ∀ t ∈ uIoc (0:ℝ) 1, ‖curve u t-curve v t‖ ≤ P*dist u v
  tan : ∀ u v, ∀ t ∈ uIoc (0:ℝ) 1, ‖deriv (curve u) t-deriv (curve v) t‖ ≤ T*dist u v
  integrable : ∀ x ∈ K, ∀ u, IntervalIntegrable
    (fun t => filamentKernel (curve u) t x) volume 0 1

namespace Layer
variable {K : Set Space} (S : Layer K)

/-- Label-to-field constant for a unit wire. -/
def cost (μ : ℝ) : NNReal :=
  ⟨|μ/(4*π)| * (S.T/S.d^2 + S.V*(4/S.d^3)*S.P), by
    have := S.hd
    have := S.hv
    have := S.hp
    have := S.ht
    positivity⟩

/-- The response to one ampere at a specified point. -/
def unit (μ : ℝ) (x : K) (u : ℝ) : Space :=
  filamentField μ 1 (S.curve u) 0 1 x

/-- Uniform Lipschitz estimate, splitting off distant label pairs
where the small-displacement kernel estimate need not apply. -/
theorem lipschitz (μ : ℝ) (x : K) : LipschitzWith (S.cost μ) (S.unit μ x) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hd := S.hd
  have hv := S.hv
  have ht := S.ht
  rw [dist_eq_norm]
  change _ ≤ |μ/(4*π)| * (S.T/S.d^2 + S.V*(4/S.d^3)*S.P) * dist u v
  by_cases h : S.P * dist u v ≤ S.d
  · have b := filamentField_perturbation μ 1 (S.curve v) (S.curve u) 0 1 x hd
      (fun t hmem => le_trans (by linarith : S.d + S.P * dist u v ≤ 2*S.d)
        (S.sep x x.property v t hmem)) (S.pos u v) (S.tan u v) (S.speed v)
      (S.integrable x x.property v) (S.integrable x x.property u)
    apply b.trans
    rw [mul_one, sub_zero,abs_one]
    exact le_of_eq (by ring)
  · have bound (w : ℝ) : ‖S.unit μ x w‖ ≤ |μ/(4*π)| * (S.V/S.d^2) := by
      simpa [unit] using filamentField_bound μ 1 (S.curve w) 0 1 x hd
        (S.integrable x x.property w)
        (fun t hmem => le_trans (by linarith : S.d ≤ 2*S.d)
          (S.sep x x.property w t hmem)) (S.speed w)
    refine (norm_sub_le _ _).trans ((add_le_add (bound u) (bound v)).trans ?_)
    rw [← mul_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hb : S.d ≤ S.P * dist u v := (lt_of_not_ge h).le
    have hl := mul_le_mul_of_nonneg_left hb (show 0 ≤ S.V*(4/S.d^3) by positivity)
    have he : S.V*(4/S.d^3)*S.d = 4*(S.V/S.d^2) := by field_simp
    rw [he] at hl
    linarith [show 0 ≤ S.T/S.d^2 * dist u v by positivity, show 0 ≤ S.V/S.d^2 by positivity]

/-- The abstract quadrature is precisely a sum of physical currents A/N. -/
theorem current_sum (μ A : ℝ) (N : ℕ) (x : K) :
    wires A N (S.unit μ x) = ∑ j ∈ Finset.range N,
      filamentField μ (A/N) (S.curve (label N j)) 0 1 x := by
  apply Finset.sum_congr rfl
  intro j _
  unfold unit filamentField
  rw [smul_smul]
  congr 1
  ring
end Layer

/-- A common field tolerance on K for two supplied winding families. The
sheet residual is separate from the calculable discretization error. -/
theorem filament_bound {K : Set Space} (S T : Layer K) (μ A B : ℝ)
    (N : ℕ) (hN : 0 < N) (goal : Space → Space) {δ : ℝ}
    (fit : ∀ x : K, ‖sheet A (S.unit μ x) + sheet B (T.unit μ x) - goal x‖ ≤ δ)
    (x : K) :
    ‖(∑ j ∈ Finset.range N, filamentField μ (A/N) (S.curve (label N j)) 0 1 x) +
      (∑ j ∈ Finset.range N, filamentField μ (B/N) (T.curve (label N j)) 0 1 x) - goal x‖ ≤
      (|A| * S.cost μ + |B| * T.cost μ) / (2*N:ℝ) + δ := by
  rw [← S.current_sum, ← T.current_sum]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (sheet A (S.unit μ x) + sheet B (T.unit μ x))
    _).trans (add_le_add (two_layers hN (S.lipschitz μ) (T.lipschitz μ) A B x) (fit x))

end PlasmaLean.Circular.Coil
