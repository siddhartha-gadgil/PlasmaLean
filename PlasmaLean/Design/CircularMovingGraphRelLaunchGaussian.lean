/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLaunch

/-! # Independent Gaussian centre moments weighted by the step majorant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Uncut mass of the nonnegative comparison measure. -/
def upperMass (θ : ℝ) := ∫ z, plus θ z ∂pairLaw

/-- Centred Gaussian centre-of-mass energy. -/
def centeredZ (θ : ℝ) (p : Space × Space) := Z θ p-3*θ/2

/-- Relative-energy offset weighted by the comparison kernel. -/
def offset (θ a : ℝ) (p : Space × Space) := plus θ p*(E₀ θ p-a)

variable {θ a : ℝ}

/-- The step majorant has uniformly bounded mass. -/
theorem upperMass_range (ht : θ ∈ Icc (15:ℝ) 15.01) :
    upperMass θ ∈ Ioo (2.550009:ℝ) 2.606081 := by
  obtain ⟨_,l,h,u,_⟩ := gaussian ht
  exact ⟨l.trans_le h,u⟩

/-- The Gaussian comparison kernel is supported on the compact panel range. -/
theorem plus_support (θ : ℝ) (p : Space × Space) (nz : plus θ p ≠ 0) :
    E₀ θ p ∈ Ico (8:ℝ) 82 :=
  by_contradiction fun b => nz (step_off _ b)

/-- Measurable relative-energy offsets at either centre have a common bound. -/
theorem offset_bound (θ : ℝ) (ha : a ∈ Icc (45:ℝ) 48.5) :
    Measurable (offset θ a) ∧ ∀ p, ‖offset θ a p‖ ≤ 16.9*42 := by
  refine ⟨(steps θ).2.1.mul (by unfold E₀ relative; fun_prop),?_⟩
  intro p
  by_cases h : plus θ p = 0
  · rw [offset,h,zero_mul,norm_zero]
    norm_num
  obtain ⟨l,u⟩ := plus_support θ p h
  obtain ⟨⟨b,c⟩,d⟩ := (steps θ).2.2 p
  rw [offset,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (b.trans c)]
  apply mul_le_mul (d.trans (by norm_num : (16.8999999999:ℝ) ≤ 16.9)) _
    (abs_nonneg _) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,l,u]

/-- Gaussian centre energy remains independent of the relative variable. -/
theorem factor_Z (pt : 0 < θ) (g h : ℝ → ℝ) :
    (∫ p, g (E₀ θ p) * h (Z θ p) ∂pairLaw) = average θ g * average θ h :=
  full_factor (by norm_num [Bosch.D] : 0 < Bosch.D)
    (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) pt g h

/-- Integrability of centre energy and its centred square on the full product. -/
theorem Z_int (pt : 0 < θ) :
    Integrable (Z θ) pairLaw ∧ Integrable (fun p => (centeredZ θ p)^2) pairLaw := by
  constructor
  · by_contra h
    have r := factor_Z pt (fun _ => 1) id
    simp only [average,id_eq,one_mul,mul_one,gamma_mass,mean_energy] at r
    rw [integral_undef h] at r
    linarith only [r,pt]
  · by_contra h
    have r := factor_Z pt (fun _ => 1) (fun x => (x-3*θ/2)^2)
    rw [(com_center pt).2] at r
    simp only [average,one_mul,mul_one,gamma_mass] at r
    unfold centeredZ at h
    rw [integral_undef h] at r
    nlinarith only [r,sq_pos_of_pos pt]

/-- The exact weighted centre mean, variance and vanishing mixed term. The
mixed term does not require centring the relative energy at its own mean. -/
theorem Z_moments (pt : 0 < θ) :
    (∫ p, plus θ p*Z θ p ∂pairLaw) = upperMass θ*(3*θ/2) ∧
    (∫ p, plus θ p*(centeredZ θ p)^2 ∂pairLaw) = upperMass θ*(1.5*θ^2) ∧
    (∫ p, offset θ 45 p*centeredZ θ p ∂pairLaw) = 0 := by
  have m : upperMass θ = average θ (step upper) := relative_int pt (step upper)
  have u := factor_Z pt (step upper) id
  have v := factor_Z pt (step upper) (fun x => (x-3*θ/2)^2)
  have w := factor_Z pt (fun x => step upper x*(x-45)) (fun x => x-3*θ/2)
  rw [← m,show average θ id = 3*θ/2 from mean_energy θ] at u
  rw [← m,(com_center pt).2] at v
  rw [(com_center pt).1,mul_zero] at w
  exact ⟨u,v,w⟩

/-- All columns entering the two majorizing polynomials are integrable,
including their signed mixed term. -/
theorem Z_columns (pt : 0 < θ) :
    Integrable (offset θ 48.5) pairLaw ∧
    Integrable (fun p => plus θ p*Z θ p) pairLaw ∧
    Integrable (fun p => plus θ p*(centeredZ θ p)^2) pairLaw ∧
    Integrable (fun p => offset θ 45 p*centeredZ θ p) pairLaw := by
  obtain ⟨i,j⟩ := Z_int pt
  obtain ⟨a,b⟩ := offset_bound θ (by norm_num : (48.5:ℝ) ∈ Icc 45 48.5)
  obtain ⟨c,d⟩ := offset_bound θ (by norm_num : (45:ℝ) ∈ Icc 45 48.5)
  have h : ∀ᵐ p ∂pairLaw, ‖plus θ p‖ ≤ 16.8999999999 := by
    filter_upwards with p
    obtain ⟨⟨l,e⟩,u⟩ := (steps θ).2.2 p
    rw [Real.norm_eq_abs,abs_of_nonneg (l.trans e)]
    exact u
  have w := (steps θ).2.1.aestronglyMeasurable (μ := pairLaw)
  exact ⟨.of_bound a.aestronglyMeasurable _ (ae_of_all _ b),i.bdd_mul w h,j.bdd_mul w h,
    (i.sub (integrable_const (3*θ/2))).bdd_mul c.aestronglyMeasurable (ae_of_all _ d)⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
