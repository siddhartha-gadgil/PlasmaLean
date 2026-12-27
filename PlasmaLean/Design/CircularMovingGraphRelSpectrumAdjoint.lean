/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetDerivative
public import PlasmaLean.Design.CircularMovingGraphRelJumpDissipation
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageLocal

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

theorem against {g : Phase → ℝ} (c : Continuous g) {C : ℝ} (b : ∀ z, ‖g z‖ ≤ C)
    (w : Total) : Integrable (fun z => w z * g z) ν := by
  apply ((L1.integrable_coeFn w).norm.mul_const C).mono'
    ((L1.integrable_coeFn w).aestronglyMeasurable.mul c.aestronglyMeasurable)
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (b z) (norm_nonneg _)

theorem adjoint (Y : RelJump.Law Species.μ) (a : Y.Paired) (δ : ℝ)
    {g : Phase → ℝ} (c : Continuous g) {C : ℝ} (b : ∀ z, ‖g z‖ ≤ C)
    (w : Total) :
    (∫ z, Y.generator 1 δ w z * g z ∂ν) =
      ∫ z, w z * (((∑ k, g (Y.phase k z))/6-g z)/δ) ∂ν := by
  let F k := fun z => w (Y.phase k z) * g z
  let J k := fun z => w z * g (Y.phase k z)
  have i (k) : Integrable (F k) ν := by
    apply (against c b (Y.pull 1 k w)).congr
    filter_upwards [Y.pull_ae 1 k w] with z e
    simp only [e,Function.comp_apply,F]
  have eq (k) : F k = J (RelJump.reverse k) ∘ Y.phase k := by
    ext z
    simp [F,J,RelJump.Law.phase,a k z.2]
  have j (k) : Integrable (J k) ν := by
    obtain ⟨l,rfl⟩ := RelJump.reverse.surjective k
    have m : AEStronglyMeasurable (J (RelJump.reverse l)) ν :=
      (L1.integrable_coeFn w).aestronglyMeasurable.mul
        (c.measurable.comp (Y.mp _).measurable).aestronglyMeasurable
    exact ((Y.mp l).integrable_comp m).mp ((eq l) ▸ i l)
  have l (k) : (∫ z, F k z ∂ν) = ∫ z, J (RelJump.reverse k) z ∂ν := by
    have d := integral_map (Y.mp k).measurable.aemeasurable
      (f:=J (RelJump.reverse k)) (by rw [(Y.mp k).map_eq];exact (j _).aestronglyMeasurable)
    rw [(Y.mp k).map_eq] at d
    rw [eq]
    exact d.symm
  have e : (fun z => Y.generator 1 δ w z * g z) =ᵐ[ν]
      fun z => ((∑ k, F k z)/6 - w z*g z)/δ := by
    filter_upwards [Y.generator_ae 1 δ w] with z hz
    simp only [hz,F,← Finset.sum_mul]
    ring
  have v : (fun z => w z * (((∑ k, g (Y.phase k z))/6-g z)/δ)) =
      fun z => ((∑ k, J k z)/6 - w z*g z)/δ := by
    ext z
    simp only [J,← Finset.mul_sum]
    ring
  rw [integral_congr_ae e,v,integral_div,integral_div,
    integral_sub ((integrable_finsetSum _ (fun k _ => i k)).div_const 6) (against c b w),
    integral_sub ((integrable_finsetSum _ (fun k _ => j k)).div_const 6) (against c b w),
    integral_div,integral_div,integral_finsetSum _ (fun k _ => i k),
    integral_finsetSum _ (fun k _ => j k)]
  simp_rw [l]
  rw [Equiv.sum_comp RelJump.reverse (fun k => ∫ z, J k z ∂ν)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
