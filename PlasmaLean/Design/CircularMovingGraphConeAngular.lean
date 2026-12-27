/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeRadial

/-! # Logarithmic comparison on a finite pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

/-- One-dimensional angular integration remaining after averaging in the
two transverse coordinates. The column bound is only required a.e. -/
theorem angular {f : ℝ → ℝ} {M R : ℝ} (i : Integrable f)
    (p : ∀ᵐ x, 0 ≤ f x) (b : ∀ᵐ x, f x ≤ M) (r : 0 < R) (z : ℝ) :
    (∫ u in (-1:ℝ)..1, f (z+R*u)) ≤ min (2*M) ((∫ x, f x)/R) := by
  have le : z+R*(-1) ≤ z+R*1 := by linarith
  rw [intervalIntegral.integral_comp_add_mul f r.ne',smul_eq_mul,intervalIntegral.integral_of_le le]
  refine le_min ?_ ?_
  · rw [inv_mul_le_iff₀ r]
    have h : (∫ x in Ioc (z+R*(-1)) (z+R*1), f x) ≤
        ∫ _ in Ioc (z+R*(-1)) (z+R*1), M :=
      integral_mono_ae i.integrableOn (integrable_const _) (ae_restrict_of_ae b)
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr le)] at h
    linarith
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral i p) (inv_pos.mpr r).le

/-- The extra radius in the singular term removes the small-radius
logarithm. This estimate does not require an L∞ bound on f. -/
theorem singular {f g : ℝ → ℝ} {C ε R : ℝ}
    (i : Integrable f) (ig : Integrable g)
    (pg : ∀ᵐ x, 0 ≤ g x) (b : ∀ᵐ x, f x ≤ C*g x + ε)
    (pc : 0 ≤ C) (r : 0 < R) (z : ℝ) :
    R * (∫ u in (-1:ℝ)..1, f (z+R*u)) ≤ C*(∫ x, g x) + 2*R*ε := by
  have le : z+R*(-1) ≤ z+R*1 := by linarith
  rw [intervalIntegral.integral_comp_add_mul f r.ne',smul_eq_mul,mul_inv_cancel_left₀ r.ne',
    intervalIntegral.integral_of_le le]
  let s := Ioc (z+R*(-1)) (z+R*1)
  have k : IntegrableOn (fun x => C*g x) s := (ig.const_mul C).integrableOn
  have h : (∫ x in s, f x) ≤ ∫ x in s, C*g x + ε :=
    integral_mono_ae i.integrableOn (k.add (integrable_const _)) (ae_restrict_of_ae b)
  rw [integral_add k (integrable_const _),integral_const_mul,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr le)] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (setIntegral_le_integral ig pg) pc)
    (le_of_eq (by ring)))

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
