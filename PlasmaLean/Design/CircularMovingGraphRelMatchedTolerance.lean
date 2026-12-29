/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedCompensated

/-! # One relative allowance for all three kinetic conditions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched


/-- A pointwise solution, including positivity on the support.
All angular coefficients are additive and allow zero density. -/
structure Realizes (k : Moments) (q l P R : ℝ) (J : Space)
    (S : Space →ₗ[ℝ] Space) (N : ℝ) (aD aE : Space)
    (c : Slots → ℝ) (b : Slots → Space) : Prop where
  nonnegative : 0 ≤ N
  neutral : q*(N/2 + N/2 - N) = 0
  rest : ∀ X, l * (k.AD * ⟪aD,X⟫/2 + k.AE * ⟪aE,X⟫) = 0
  current : ∀ X, q*l * (k.RD * ⟪aD,X⟫/2 - k.RE * ⟪aE,X⟫) = ⟪J,X⟫
  stress : ∀ X, l^2 * (N*k.total*‖X‖^2 + k.Q * tensor c b X) = P*‖X‖^2 + ⟪S X,X⟫
  range : ∀ u : Space, ‖u‖ ≤ R →
    shape N aD c b u ∈ Icc (N/2) (3*N/2) ∧ shape N aE c b u ∈ Icc (N/2) (3*N/2) ∧
    shape N 0 c b u ∈ Icc (N/2) (3*N/2)

/-- The same relative tolerance works for all moment lists with
bounded ratios. Only the current weighted by the local momentum
scale has to be small relative to pressure. -/
theorem tolerance {M : ℝ} (m : 0 < M) :
    ∃ η : ℝ, 0 < η ∧ ∀ (k : Moments) {q l P R : ℝ} {J : Space}
        {S : Space →ₗ[ℝ] Space}, 0 < q → 0 < l → 0 ≤ P → 0 ≤ R →
      16*k.total*R^2 ≤ M*k.Q →
      8*R*(2*k.AE+k.AD)*k.total ≤ M*(q*k.determinant) →
      (∀ X, |⟪S X,X⟫| ≤ η * P * ‖X‖^2) → l*‖J‖ ≤ η*P →
      Realizes k q l P R J S (k.count l (P + thirdTrace S))
        (k.deuteron q l J) (k.electron q l J) (k.adjust weights l) (axes S) := by
  let η : ℝ := min (1/2) M⁻¹
  have p : 0 < η := by unfold η; positivity
  have e : η ≤ 1/2 := min_le_left _ _
  have z : M*η ≤ 1 := (mul_le_mul_of_nonneg_left (min_le_right _ _) m.le).trans_eq
    (mul_inv_cancel₀ m.ne')
  refine ⟨η,p,?_⟩
  intro k q l P R J S hq hl hp hr b d h i
  have s : 16*k.total*R^2*η ≤ k.Q := by
    linarith [mul_le_mul_of_nonneg_right b p.le,mul_le_mul_of_nonneg_right z k.quad.le]
  have j : 8*R*(2*k.AE+k.AD)*k.total*(l*‖J‖) ≤ P*q*k.determinant := by
    have u := mul_pos hq k.invertible
    refine (mul_le_mul d i (by positivity) (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_right z (mul_nonneg hp u.le)]
  refine ⟨k.count_nonneg ((div_nonneg hp zero_le_two).trans (Moments.positive_pressure hp e h)) _,
    by ring, k.rest q l J,k.current hq hl J,k.stress_prescribed hl,?_⟩
  exact fun u r => (k.compensated hp e s h hq hl j r).2

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
