/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLocalEnergy

/-! # Ideal displacement work in a current-free plasma region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.LocalEnergy

open Fields.QSRank AmbientShift
open scoped RealInnerProductSpace

variable {U : Set Space} {V B : Space → Space}

private theorem curl_reg (cv : ContDiff ℝ 2 V) :
    ContDiff ℝ 1 (fieldCurl V) := by
  have eq : fieldCurl V = curlCLM ∘ fderiv ℝ V := by
    funext x
    rw [fieldCurl,Forms.curlOp_eq_curl]
    rfl
  rw [eq]
  exact curlCLM.contDiff.comp (cv.fderiv_right (by norm_num))

private theorem mag_work (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) :
    Integrable (fun x => ⟪fieldCurl (fieldCurl V) x,V x⟫) ∧
    (∫ x, ⟪fieldCurl (fieldCurl V) x,V x⟫) = ∫ x, ‖fieldCurl V x‖ ^ 2 := by
  have cq := curl_reg cv
  obtain ⟨cy,ky⟩ := compact_cross (cv.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2))
    kv (subset_univ _) isOpen_univ cq.contDiffOn
  have i : Integrable _ volume := (continuous_fieldDiv cy).integrable_of_hasCompactSupport (div_support ky)
  have m : Integrable (fun x => ‖fieldCurl V x‖ ^ 2) := by
    apply (cq.continuous.norm.pow 2).integrable_of_hasCompactSupport
    apply hasCompactSupport_of_vanish kv.isCompact
    intro x hx
    have e := (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq (𝕜 := ℝ)
    simp [fieldCurl,e,curlOp]
  have eq (x) : ⟪fieldCurl (fieldCurl V) x,V x⟫ =
      ‖fieldCurl V x‖ ^ 2 - fieldDiv (fun y => cross (V y) (fieldCurl V y)) x := by
    rw [CurvedFace.curl_div_pair (cv.of_le (by norm_num)) cq,real_inner_self_eq_norm_sq,
      sub_sub_cancel]
  simp_rw [eq]
  exact ⟨m.sub i,by rw [integral_sub m i, integral_fieldDiv_eq_zero cy ky, sub_zero]⟩

private theorem pressure_work (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) :
    Integrable (fun x => ⟪V x,gradient (fieldDiv V) x⟫) ∧
    (∫ x, ⟪V x,gradient (fieldDiv V) x⟫) = -(∫ x, fieldDiv V x ^ 2) := by
  have c : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  have d : ContDiff ℝ 1 (fieldDiv V) := by
    have f : ContDiff ℝ 1 (fderiv ℝ V) := cv.fderiv_right (by norm_num)
    unfold fieldDiv divOp
    fun_prop
  have cy := d.smul c
  have ky := kv.smul_left (f := fieldDiv V)
  have i : Integrable _ volume := (continuous_fieldDiv cy).integrable_of_hasCompactSupport (div_support ky)
  have m : Integrable (fun x => fieldDiv V x ^ 2) := by
    apply (d.continuous.pow 2).integrable_of_hasCompactSupport
    apply hasCompactSupport_of_vanish (div_support kv).isCompact
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have eq (x) : ⟪V x,gradient (fieldDiv V) x⟫ =
      fieldDiv (fieldDiv V • V) x - fieldDiv V x ^ 2 := by
    change _ = fieldDiv (fun y => fieldDiv V y • V y) x - _
    rw [fieldDiv_smul (d.differentiable one_ne_zero x) (c.differentiable one_ne_zero x),
      QSRank.along,real_inner_comm,inner_gradient_left,pow_two,add_sub_cancel_right]
  simp_rw [eq]
  exact ⟨i.sub m,by rw [integral_sub i m,integral_fieldDiv_eq_zero cy ky,zero_sub]⟩


/-- Linearized Lorentz and adiabatic pressure forces on a region with constant
pressure and no background current. -/
def force (μ γ p : ℝ) (B V : Space → Space) (x : Space) : Space :=
  let A := fun y => cross (V y) (B y)
  μ⁻¹ • cross (fieldCurl (fieldCurl A) x) (B x) + (γ*p) • gradient (fieldDiv V) x

private theorem force_pair (μ γ p : ℝ) (B V : Space → Space) (x : Space) :
    let A := fun y => cross (V y) (B y)
    ⟪V x,force μ γ p B V x⟫ = -μ⁻¹ * ⟪fieldCurl (fieldCurl A) x,A x⟫ +
      (γ*p) * ⟪V x,gradient (fieldDiv V) x⟫ := by
  have tri (w : Space) : ⟪V x,cross w (B x)⟫ = -⟪w,cross (V x) (B x)⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  simp only [force,inner_add_right,real_inner_smul_right,tri,mul_neg,neg_mul]

/-- The negative work of the linearized force is exactly the sum of magnetic and
compressional energies. The integral only samples the support of the displacement. -/
theorem work (μ γ p : ℝ) (vac : VacuumField U B)
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) (sub : tsupport V ⊆ U) :
    -(∫ x, ⟪V x,force μ γ p B V x⟫) =
      μ⁻¹ * (∫ x, ‖fieldCurl (fun y => cross (V y) (B y)) x‖ ^ 2) +
      (γ*p) * (∫ x, fieldDiv V x ^ 2) := by
  obtain ⟨ca,ka⟩ := compact_cross cv kv sub vac.isOpen vac.contDiffOn
  obtain ⟨im,em⟩ := mag_work ca ka
  obtain ⟨ip,ep⟩ := pressure_work cv kv
  simp_rw [force_pair]
  rw [integral_add (im.const_mul _) (ip.const_mul _),integral_const_mul,integral_const_mul,
    em,ep]
  ring

/-- Stability against every ideal displacement supported strictly within the region. -/
theorem stable {μ γ p : ℝ} (pm : 0 < μ) (pg : 0 ≤ γ) (pp : 0 ≤ p) (vac : VacuumField U B)
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) (sub : tsupport V ⊆ U) :
    0 ≤ -(∫ x, ⟪V x,force μ γ p B V x⟫) := by
  rw [work μ γ p vac cv kv sub]
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr pm.le) (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg (mul_nonneg pg pp) (integral_nonneg fun _ => sq_nonneg _))

end Persist.LocalEnergy
end PlasmaLean.Circular.Construction.Flow
