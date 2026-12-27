/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterIncident

/-! # The signed product derivative estimate on the physical phase box -/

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

/-- The exact accepted rate has a bounded value and first derivative on
the fixed incident box for each multiplier, including signed multipliers. -/
theorem rate_c1 (c q : ℝ) :
    ContDiff ℝ 1 (scaledRate c q) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ incomingBox, firstSize (scaledRate c q) z ≤ M := by
  have d : ContDiff ℝ 1 (scaledRate c q) :=
    contDiff_const.mul ((accepted_smooth c).of_le (by simp))
  obtain ⟨M,b⟩ := box_compact.exists_bound_of_continuousOn
    (firstSize_continuous d).continuousOn
  exact ⟨d,max M 0,le_max_right _ _,fun z hz =>
    (le_abs_self _).trans ((b z hz).trans (le_max_left _ _))⟩

/-- The phase bound implies the required single-species mass bound.
Only the incident box enters this estimate. -/
theorem fuelSize_box {f : Space → ℝ} {A : ℝ}
    (b : ∀ x ∈ fuelBox, ‖f x‖ ≤ A) : fuelSize f ≤ A * volume.real fuelBox := by
  have t : IsCompact fuelBox := isCompact_closedBall _ _
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrableOn_const t.measure_lt_top.ne)
    ((ae_restrict_mem t.measurableSet).mono b)

namespace ProductChart

variable {out : Space × Space → Direction → Space} (a : ProductChart out)

/-- Bound the exact laboratory gradient by the two fuel derivative integrals
and the undifferentiated incident factors. -/
theorem source_variation (c q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f g : Space → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      Integrable (fun y => ‖fderiv ℝ (a.source c q f g) y‖) ∧
      (∫ y, ‖fderiv ℝ (a.source c q f g) y‖) ≤
        K * (fuelSize f * fuelSize g + fuelSize f * fuelVariation g +
          fuelVariation f * fuelSize g) := by
  obtain ⟨C,p,b⟩ := a.integrated_gradient
  obtain ⟨d,M,w,t⟩ := rate_c1 c q
  refine ⟨C*M,mul_nonneg p w,?_⟩
  intro f g r s
  have u : ContDiff ℝ 1 (pairDensity (scaledRate c q) f g) :=
    d.mul ((r.comp contDiff_fst).mul (s.comp contDiff_snd))
  obtain ⟨i,v⟩ := b _ u (pair_support c q f g)
  rw [mul_assoc]
  exact ⟨i,v.trans (mul_le_mul_of_nonneg_left
    (firstSize_pair r s d t (pair_support c q f g)) p)⟩

/-- On a fixed phase box the constant is independent of the momentum
derivatives of the incident profiles and of their signs. -/
theorem source_gradient (c q : ℝ) {A : ℝ} (p : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f g : Space → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ x ∈ fuelBox, ‖f x‖ ≤ A) → (∀ x ∈ fuelBox, ‖g x‖ ≤ A) →
      Integrable (fun y => ‖fderiv ℝ (a.source c q f g) y‖) ∧
      (∫ y, ‖fderiv ℝ (a.source c q f g) y‖) ≤
        K * (1 + fuelVariation f + fuelVariation g) := by
  obtain ⟨C,t,b⟩ := a.source_variation c q
  let B := A * volume.real fuelBox
  have u : 0 ≤ B := mul_nonneg p measureReal_nonneg
  refine ⟨C*(B*B+B),by positivity,?_⟩
  intro f g r s i j
  obtain ⟨e,h⟩ := b f g r s
  refine ⟨e,h.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t
  have h₁ : fuelSize f ≤ B := fuelSize_box i
  have h₂ : fuelSize g ≤ B := fuelSize_box j
  have h₃ : 0 ≤ fuelSize g := integral_nonneg fun _ => norm_nonneg _
  have h₄ : 0 ≤ fuelVariation f := integral_nonneg fun _ => norm_nonneg _
  have h₅ : 0 ≤ fuelVariation g := integral_nonneg fun _ => norm_nonneg _
  refine (add_le_add (add_le_add (mul_le_mul h₁ h₂ h₃ u)
    (mul_le_mul_of_nonneg_right h₁ h₅)) (mul_le_mul_of_nonneg_left h₂ h₄)).trans ?_
  linarith only [u,mul_nonneg (mul_self_nonneg B) h₄,mul_nonneg (mul_self_nonneg B) h₅]

end ProductChart

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
