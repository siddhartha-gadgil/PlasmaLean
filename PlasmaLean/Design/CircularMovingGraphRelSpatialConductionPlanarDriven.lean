/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarFeedback

/-! # Relativistic current estimates inside the driven Riemann fan -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
variable {m t T C e L : ℝ} {J : ℝ × ℝ → Space} {X Y : Space} {W : ℝ → Space}

theorem derivative_le (hm : 0 < m) (p a : Space) :
    ‖fderiv ℝ (V m) p a‖ ≤ ‖a‖/m := by
  have hp := hm.trans_le (energy_mass m p)
  have formula : fderiv ℝ (V m) p a =
      (H m p)⁻¹ • (a - ⟪V m p,a⟫ • V m p) := by
    rw [velocity_deriv hm,inverse_deriv hm,V,real_inner_smul_left]
    ext i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply]
    field_simp
    ring
  have norm : ‖a - ⟪V m p,a⟫ • V m p‖ ≤ ‖a‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (V m p) a,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (V_bound hm p) 2)
      (sq_nonneg ⟪V m p,a⟫)
    nlinarith [sq_nonneg ⟪V m p,a⟫]
  rw [formula,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right norm hp.le).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) hm (energy_mass m p))

theorem response_le (hm : 0 < m) (E B p : Space) :
    |response m E B p| ≤ (‖E‖ + ‖B‖)/m := by
  rw [← Real.norm_eq_abs]
  apply (PiLp.norm_apply_le _ _).trans
  apply (derivative_le hm _ _).trans
  apply div_le_div_of_nonneg_right _ hm.le
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((Fields.norm_cross_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (V_bound hm p))))

theorem response_add (m : ℝ) (E B E' B' p : Space) :
    response m (E+E') (B+B') p = response m E B p + response m E' B' p := by
  simp only [response,← crossBilinear_apply,map_add,PiLp.add_apply]
  ring

/-- Lorentz source for the distribution being tested against the
*actual* current-driven characteristic modes. -/
def feedback (m : ℝ) (J : ℝ × ℝ → Space) (z : ℝ × ℝ) (p : Space) :=
  response m (Line.electric 0 J z) (Line.magnetic 0 J z) p

theorem CurrentBox.response_bound (b : CurrentBox C J) (hm : 0 < m) (ht : 0 ≤ t)
    (x : ℝ) (p : Space) : |feedback m J (t,x) p| ≤ 4*C*t/m := by
  obtain ⟨a,c⟩ := b.fields ht x
  exact (response_le hm _ _ _).trans (div_le_div_of_nonneg_right (by linarith) hm.le)

theorem CurrentBox.feedback_meas (b : CurrentBox C J) (hm : 0 < m) :
    Measurable (Function.uncurry (feedback m J)) := by
  have dv := (V_smooth hm).continuous_fderiv (by simp)
  have comp : Continuous (fun u : Space × Space × Space => response m u.2.1 u.2.2 u.1) := by
    unfold response
    simp_rw [← crossBilinear_apply]
    have v := (V_smooth hm).continuous
    fun_prop
  exact comp.measurable.comp
    (measurable_snd.prodMk ((b.meas_fields.1.prodMk b.meas_fields.2).comp measurable_fst))

/-- On the open fan the free field is constant even with the strict
step convention of the nonlinear comparison solution. -/
theorem actual_fan {x : ℝ} (lo : -t < x) (hi : x < t)
    (h : ∀ y, W y = if y < 0 then X else Y) (J : ℝ × ℝ → Space) (p : Space) :
    response m (Line.electric W J (t,x)) (Line.magnetic W J (t,x)) p =
    response m (fanE X Y) (fanB X Y) p + feedback m J (t,x) p := by
  have u : x-t < 0 := by linarith
  have v : ¬ x + t < 0 := by linarith
  have val : Line.electric W 0 (t,x) = fanE X Y ∧ Line.magnetic W 0 (t,x) = fanB X Y := by
    constructor <;> ext i <;> fin_cases i <;>
      simp [Line.electric,Line.magnetic,recoverE,recoverB,p₀,m₀,p₁,m₁,Line.normal,
        Line.mode,Line.driven,h,fanE,fanB,u,v] <;> ring
  obtain ⟨a,b⟩ := Line.split W J (t,x)
  rw [a,b,val.1,val.2,response_add]
  rfl

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
