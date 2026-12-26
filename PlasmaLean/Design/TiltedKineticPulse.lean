/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.MagneticCollar
public import PlasmaLean.Theory.Stability.TiltedWallPulse

/-!
# Fixed-time tests for a smooth current layer on a dilated toroidal interface

Spatial dilation keeps field strengths and pressure fixed, increases distance
to the conducting liner and reduces tangential geometric derivatives.
It also increases the total meridional Ampère circulation. The inequalities
here keep these dependencies explicit in the finite-pulse comparison.
-/
public section
noncomputable section
namespace PlasmaLean.Design.TiltedKineticPulse

open Fields Vacuum Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

/-- The one-dimensional front can use the direction of the magnetic jump
whenever twice the permeability times pressure exceeds its squared norm. -/
theorem positive_incoming_projection {H V : Space} {μ p : ℝ}
    (hjump : ‖V‖ ^ 2 - ‖H‖ ^ 2 = 2 * μ * p) (hsmall : ‖V - H‖ ^ 2 < 2 * μ * p) :
    0 < ⟪H, V - H⟫ := by
  have h := norm_add_sq_real H (V - H)
  rw [add_sub_cancel] at h
  linarith

/-- Exact magnetic divergence for the smooth transition built with the
relative primitive in the collar. The comparison field may vary along the wall. -/
theorem layer_divergence {H A : Space → Space} {x : Space}
    (hH : DifferentiableAt ℝ H x) (hA : ContDiffAt ℝ 2 A x) :
    fieldDiv (fun y => H y + curl (fderiv ℝ A y)) x = fieldDiv H x := by
  have h := Equilibrium.MagneticCollar.corrected_div (χ := fun _ => (1 : ℝ)) (A := A) hH
    (by simpa only [one_smul] using hA)
  have heq : Equilibrium.MagneticCollar.corrected H A (fun _ => 1) =
      fun y => H y + curl (fderiv ℝ A y) := by
    funext y
    rw [Equilibrium.MagneticCollar.corrected]
    simp only [one_smul]
  rwa [heq] at h

/-- A local comparison error with initial size C/L stays small for a fixed
pulse. Here the differential inequality comes from continuous dependence of
smooth kinetic and Maxwell data on each finite domain of dependence. -/
theorem finite_time_error {err derivErr : ℝ → ℝ} {T K C L : ℝ} (hL : 0 < L)
    (hc : ContinuousOn err (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt err (derivErr t) t)
    (hineq : ∀ t ∈ Ioo 0 T, derivErr t ≤ K * err t) (hinit : err 0 ≤ C / L)
    {t : ℝ} (ht : t ∈ Icc 0 T) : L * err t ≤ C * Real.exp (K * t) := by
  have hr := (Stability.TiltedWallPulse.energy_comparison hc hd hineq ht).trans
    (mul_le_mul_of_nonneg_right hinit (Real.exp_pos _).le)
  calc
    L * err t ≤ L * (C / L * Real.exp (K * t)) := mul_le_mul_of_nonneg_left hr hL.le
    _ = _ := by field_simp

/-- On a centered layer the first normal moment of the current vanishes.
The affine area factor of a normal ribbon then leaves exactly the surface
current contribution, even when the meridional cut is curved. -/
theorem ribbon_current {ν : Measure ℝ} {j : ℝ → ℝ} (a b : ℝ)
    (hj : Integrable j ν) (hm : Integrable (fun z => z * j z) ν)
    (center : ∫ z, z * j z ∂ν = 0) :
    ∫ z, (a + b * z) * j z ∂ν = a * ∫ z, j z ∂ν := by
  have eq (z : ℝ) : (a + b * z) * j z = a * j z + b * (z * j z) := by ring
  simp_rw [eq]
  rw [integral_add (hj.const_mul _) (hm.const_mul _), integral_const_mul,
    integral_const_mul, center, mul_zero, add_zero]

/-- A fixed enclosed-current budget puts an upper bound on geometric
dilation at a fixed sheet and fixed field strength. Combine it with the
minimum dilation for kinetic accuracy or a particle-free vacuum buffer. -/
theorem dilation_budget {D currentPerScale allowance clearancePerScale distance : ℝ}
    (hI : 0 < currentPerScale) (hclear : 0 ≤ clearancePerScale)
    (hbudget : D * currentPerScale ≤ allowance) (hneed : distance < D * clearancePerScale) :
    distance * currentPerScale < allowance * clearancePerScale := by
  calc
    distance * currentPerScale < D * clearancePerScale * currentPerScale :=
      mul_lt_mul_of_pos_right hneed hI
    _ = D * currentPerScale * clearancePerScale := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget hclear

end PlasmaLean.Design.TiltedKineticPulse
