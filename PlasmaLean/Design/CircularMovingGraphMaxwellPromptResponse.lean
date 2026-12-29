/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptMean

/-! # Pairing the Maxwell deficit with any smooth detector -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

namespace Prompt

open Real Bath.Burn.Rel.Flight.Species
variable {A B : Space → Space} {U : State}

/-- A magnetic test of the launch response, in the conventions of
`Kirchhoff.magnetic_test`. -/
def response (U : State) (B A : Space → Space) (t : ℝ) :=
  (∫ x, ⟪B x,A x⟫) - ∫ x, ⟪readB (free t U x),A x⟫

theorem response_rate (d : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence U φ ψ = 0)
    (u : ∀ᵐ x, U x = magnetic (B x)) (m : MemLp B 2 volume)
    (c : ContDiff ℝ ∞ A) (k : HasCompactSupport A)
    {t : ℝ} (p : 0 < t) :
    response U B A t / t = 1/(8*π) * ∫ θ : Ray,
      (rate B A t θ + rate B A t (-θ)) ∂sphereLaw := by
  have c' : ContDiff ℝ 1 A := c.of_le (by simp)
  have h := rate_int c' k m t
  rw [response,magnetic_test d u c k,antipodal h]
  simp_rw [beam_loss c' k m p]
  rw [integral_sub (integrable_const _) (h.const_mul _),integral_const,integral_const_mul,
    smul_eq_mul,sphere_area]
  have q := pi_pos
  field_simp
  ring

theorem pairing_magnetic {A : Space → Space} {V : State}
    (v : ∀ᵐ x, V x = magnetic (A x)) (T : State) :
    (inner ℂ T V).re = ∫ x, ⟪readB (T x),A x⟫ := by
  rw [L2.inner_def,← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [v] with x j
  rw [j]
  exact pair_injB _ _

theorem response_pair {V : State} (u : ∀ᵐ x, U x = magnetic (B x))
    (v : ∀ᵐ x, V x = magnetic (A x)) (t : ℝ) :
    response U B A t = (inner ℂ (U - free t U) V).re := by
  rw [response,inner_sub_left,Complex.sub_re,pairing_magnetic v,pairing_magnetic v]
  congr 1
  apply integral_congr_ae
  filter_upwards [u] with x j
  rw [j]
  have e : readB (magnetic (B x)) = B x := by
    ext i
    fin_cases i <;> simp [readB,magnetic]
  rw [e]

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
