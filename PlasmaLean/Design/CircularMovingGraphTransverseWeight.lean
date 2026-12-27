/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCone

/-! # Weighted tangential averages of retarded fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

abbrev Tangent := EuclideanSpace ℝ (Fin 2)

def beta (x : Tangent) := exp (-√(1+‖x‖^2))

theorem beta_integrable : Integrable beta := by
  have i : Integrable (fun x : Tangent => exp (-‖x‖)) := by
    apply (integrable_fun_norm_addHaar volume (f := fun y => exp (-y))).mpr
    simpa [Tangent,smul_eq_mul] using
      integrableOn_rpow_mul_exp_neg_rpow (s := 1) (p := 1) (by norm_num) (by norm_num)
  apply i.mono' (by unfold beta; fun_prop)
  filter_upwards with x
  rw [beta,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp,neg_le_neg_iff]
  exact le_sqrt_of_sq_le (by linarith)

theorem beta_move {T : ℝ} (x y : Tangent) (hy : ‖y‖ ≤ T) :
    beta x ≤ exp T * beta (x+y) := by
  rw [beta,beta,← exp_add,exp_le_exp]
  have p := norm_nonneg y
  have q : ‖x‖ ≤ √(1+‖x‖^2) := le_sqrt_of_sq_le (by linarith)
  have u : √(1+‖x+y‖^2) ≤ √(1+‖x‖^2)+‖y‖ := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
      sq_sqrt (show 0 ≤ 1+‖x‖^2 by positivity)]
  linarith

def col (f : Tangent → ℝ) := ∫ x, beta x * f x

variable {M T : ℝ} {f : Tangent → ℝ}

theorem weighted_integrable (m : Measurable f) (p : ∀ x, 0 ≤ f x) (b : ∀ x, f x ≤ M) :
    Integrable (fun x => beta x * f x) := by
  apply (beta_integrable.mul_const M).mono' (beta_integrable.aestronglyMeasurable.mul
    m.aestronglyMeasurable)
  filter_upwards with x
  have h : 0 ≤ beta x := (exp_pos _).le
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h (p _))]
  exact mul_le_mul_of_nonneg_left (b x) h

theorem col_translate (m : Measurable f) (p : ∀ x, 0 ≤ f x) (b : ∀ x, f x ≤ M)
    {y : Tangent} (hy : ‖y‖ ≤ T) : col (fun x => f (x+y)) ≤ exp T * col f := by
  unfold col
  rw [← integral_add_right_eq_self (fun x => beta x * f x) y,← integral_const_mul]
  apply integral_mono (weighted_integrable (m.comp (measurable_id.add measurable_const))
      (fun _ => p _) (fun _ => b _))
    (((weighted_integrable m p b).comp_add_right y).const_mul _)
  intro x
  exact (mul_le_mul_of_nonneg_right (beta_move x y hy) (p _)).trans_eq (mul_assoc _ _ _)

/-- A nonnegative bounded measurable representative of a spacetime
discrepancy, in time, normal, and tangential coordinates. -/
structure Box where
  val : ℝ → ℝ → Tangent → ℝ
  bound : ℝ
  nonneg : ∀ s z x, 0 ≤ val s z x
  le : ∀ s z x, val s z x ≤ bound
  meas : Measurable (fun p : ℝ × ℝ × Tangent => val p.1 p.2.1 p.2.2)

namespace Box
variable (f : Box)

def column (s z : ℝ) := col (f.val s z)
def mass (s : ℝ) := ∫ z, f.column s z

theorem section_meas (s z : ℝ) : Measurable (f.val s z) :=
  f.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem integ (s z : ℝ) : Integrable (fun x => beta x*f.val s z x) :=
  weighted_integrable (f.section_meas s z) (f.nonneg s z) (f.le s z)

theorem col_pos (s z : ℝ) : 0 ≤ f.column s z :=
  integral_nonneg fun x => mul_nonneg (exp_pos _).le (f.nonneg s z x)

theorem col_bdd (s z : ℝ) : f.column s z ≤ (∫ x, beta x)*f.bound := by
  rw [← integral_mul_const]
  exact integral_mono (f.integ s z) (beta_integrable.mul_const _)
    fun x => mul_le_mul_of_nonneg_left (f.le _ _ _) (exp_pos _).le

end Box

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
