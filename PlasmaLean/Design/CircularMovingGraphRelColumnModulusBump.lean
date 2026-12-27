/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulus

/-! # Normalized smooth radial kernels with a flat central region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Metric Real
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def shape (x : X) := smoothTransition (16*(1-‖x‖^2)/7)

private theorem shape_smooth : ContDiff ℝ ∞ (shape (X:=X)) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul
    (contDiff_const.sub (contDiff_id.norm_sq ℝ))).div_const _)

omit [InnerProductSpace ℝ X] in
private theorem shape_off (x : X) (h : 1 ≤ ‖x‖) : shape x = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith)

omit [InnerProductSpace ℝ X] in
private theorem shape_one (x : X) (h : ‖x‖ ≤ 3/4) : shape x = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

variable [FiniteDimensional ℝ X]

private theorem shape_compact : HasCompactSupport (shape (X:=X)) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx => ?_
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (shape_off _ h.le))

variable [MeasureSpace X]

/-- Plateau height at unit scale. -/
def height (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasureSpace X] :=
  (∫ x : X, shape x)⁻¹

def bump (η : ℝ) (x : X) := (height X / η^Module.finrank ℝ X) * shape (η⁻¹ • x)

variable {η : ℝ}

omit [FiniteDimensional ℝ X] in
theorem bump_smooth (η : ℝ) : ContDiff ℝ ∞ (bump (X:=X) η) :=
  contDiff_const.mul (shape_smooth.comp (contDiff_const.smul contDiff_id))

omit [FiniteDimensional ℝ X] in
theorem bump_radial (η : ℝ) {x y : X} (l : ‖x‖ = ‖y‖) : bump η x = bump η y := by
  simp only [bump,shape,norm_smul,l]

omit [FiniteDimensional ℝ X] in
theorem bump_off (p : 0 < η) {x : X} (a : η ≤ ‖x‖) : bump η x = 0 := by
  have l : 1 ≤ ‖η⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ η⁻¹),le_inv_mul_iff₀ p,mul_one]
    exact a
  rw [bump,shape_off _ l,mul_zero]

omit [FiniteDimensional ℝ X] in
theorem bump_plateau (p : 0 < η) {x : X} (l : ‖x‖ ≤ 3*η/4) :
    bump η x = height X / η^Module.finrank ℝ X := by
  have a : ‖η⁻¹ • x‖ ≤ 3/4 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ η⁻¹),inv_mul_le_iff₀ p]
    linarith
  rw [bump,shape_one _ a,mul_one]

theorem bump_compact (p : 0 < η) : HasCompactSupport (bump (X:=X) η) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 η) fun x hx => ?_
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (bump_off p h.le))

variable [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]

theorem height_pos (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [Measure.IsAddHaarMeasure (volume : Measure X)] : 0 < height X := by
  apply inv_pos.mpr
  exact shape_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero shape_compact
    (fun _ => smoothTransition.nonneg _) (by rw [shape_one (0:X) (by norm_num)]; norm_num)

theorem bump_nonneg (p : 0 < η) (x : X) : 0 ≤ bump η x :=
  mul_nonneg (div_nonneg (height_pos X).le (by positivity)) (smoothTransition.nonneg _)

theorem bump_integral (p : 0 < η) : (∫ x : X, bump η x) = 1 := by
  have a : 0 < ∫ x : X, shape x := inv_pos.mp (height_pos X)
  unfold bump height
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume shape p.le,
    smul_eq_mul]
  field_simp

/-- Bounds uniform over every positive choice of smoothing scale. -/
theorem bump_bounds : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ x : X,
    bump η x ≤ C / η ^ Module.finrank ℝ X ∧
    ‖fderiv ℝ (bump η) x‖ ≤ C / η ^ (Module.finrank ℝ X + 1) := by
  obtain ⟨D,hD⟩ := ((shape_compact (X:=X)).fderiv ℝ).exists_bound_of_continuous
    (shape_smooth.continuous_fderiv (by simp))
  have h := height_pos X
  refine ⟨height X * max D 1,by positivity,fun η p x => ⟨?_,?_⟩⟩
  · exact (mul_le_of_le_one_right (div_nonneg h.le (by positivity))
      (smoothTransition.le_one _)).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right h.le (le_max_right D 1)) (by positivity))
  let L := η⁻¹ • ContinuousLinearMap.id ℝ X
  have a := ((shape_smooth.differentiable (by simp) (L x)).hasFDerivAt.comp x
    L.hasFDerivAt).const_mul (height X / η^Module.finrank ℝ X)
  have eq : fderiv ℝ (bump η) x = (height X / η^Module.finrank ℝ X) •
      (fderiv ℝ shape (L x)).comp L := a.fderiv
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ height X / η^Module.finrank ℝ X)]
  have hl : ‖L‖ ≤ η⁻¹ := by
    unfold L
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ η⁻¹)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  calc
    _ ≤ height X / η^Module.finrank ℝ X * (max D 1 * η⁻¹) :=
      mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ((hD _).trans (le_max_left D 1)) hl (norm_nonneg _) (by positivity)))
        (by positivity)
    _ = _ := by rw [pow_succ]; ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
