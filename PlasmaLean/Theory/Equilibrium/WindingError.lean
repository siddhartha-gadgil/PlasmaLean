/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FieldVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A finite winding perturbation at a free plasma sheet

Hold the plasma current and interface fixed and replace only the impressed
winding. At positive standoff the incremental vacuum field has a common trace
on the two sides of the plasma. This cancels the quadratic field error in
the total-pressure jump and preserves the sheet-current density exactly.
-/
public section
noncomputable section
namespace PlasmaLean.Equilibrium.WindingError

open Fields MeasureTheory Set
open scoped RealInnerProductSpace

/-- Pressure-jump error, expressed in squared magnetic field units. -/
theorem strength_jump_change (outside inside perturbation : Space) :
    (‖outside + perturbation‖ ^ 2 - ‖inside + perturbation‖ ^ 2) -
      (‖outside‖ ^ 2 - ‖inside‖ ^ 2) = 2 * ⟪outside - inside, perturbation⟫ := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_sub_left]
  ring

/-- The pressure tolerance is proportional to the original tangential jump.
A large common guide field contributes only through this jump. -/
theorem pressure_jump_error {μ e : ℝ} (hμ : 0 < μ) (outside inside v : Space)
    (hv : ‖v‖ ≤ e) :
    |((‖outside + v‖ ^ 2 - ‖inside + v‖ ^ 2) -
      (‖outside‖ ^ 2 - ‖inside‖ ^ 2)) / (2 * μ)| ≤ ‖outside - inside‖ * e / μ := by
  rw [strength_jump_change, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    abs_of_pos (by positivity : 0 < 2 * μ)]
  have h := (abs_real_inner_le_norm (outside - inside) v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  calc
    _ = |⟪outside - inside, v⟫| / μ := by field_simp
    _ ≤ _ := by gcongr

/-- Ampère sheet current density for the outward normal and outer minus inner traces. -/
def currentDensity (μ : ℝ) (normal outside inside : Space) : Space :=
  μ⁻¹ • cross normal (outside - inside)

/-- Replacing a separated winding leaves the free sheet current unchanged
when both original traces are perturbed by the same field. -/
theorem currentDensity_common (μ : ℝ) (n outside inside v : Space) :
    currentDensity μ n (outside + v) (inside + v) = currentDensity μ n outside inside := by
  simp [currentDensity]

/-- Increment of the full force per unit area on the original current sheet,
including the tangential force from a field-normal error. -/
theorem sheet_force_error {μ e : ℝ} (hμ : 0 < μ) (n outside inside v avg : Space)
    (hn : ‖n‖ = 1) (hv : ‖v‖ ≤ e) :
    ‖cross (currentDensity μ n outside inside) (avg + v) -
      cross (currentDensity μ n outside inside) avg‖ ≤ ‖outside - inside‖ * e / μ := by
  rw [← cross_sub_right, add_sub_cancel_left]
  have hK : ‖currentDensity μ n outside inside‖ ≤ μ⁻¹ * ‖outside - inside‖ := by
    rw [currentDensity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hμ.le)
    simpa only [hn, one_mul] using norm_cross_le n (outside - inside)
  calc
    _ ≤ ‖currentDensity μ n outside inside‖ * ‖v‖ := norm_cross_le _ _
    _ ≤ (μ⁻¹ * ‖outside - inside‖) * e := mul_le_mul hK hv (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A positive separation converts the surface Stokes estimate for a winding
phase grid of spacing Δ to a uniform, dimensional field-error allowance. -/
theorem winding_standoff {Y : Type*} [MeasurableSpace Y] (area : Measure Y)
    [IsFiniteMeasure area] (dist : Y → ℝ) {Δ d error : ℝ} (hΔ : 0 ≤ Δ) (hd : 0 < d)
    (hsep : ∀ᵐ y ∂area, d ≤ dist y) (hint : Integrable (fun y => (dist y ^ 3)⁻¹) area)
    (hfield : error ≤ Δ / (4 * Real.pi) * ∫ y, (dist y ^ 3)⁻¹ ∂area) :
    error ≤ Δ / (4 * Real.pi) * (area.real univ * (d ^ 3)⁻¹) := by
  apply hfield.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := integral_mono_ae hint (integrable_const ((d ^ 3)⁻¹)) (hsep.mono fun y hy =>
    inv_anti₀ (pow_pos hd 3) (pow_le_pow_left₀ hd.le hy 3))
  simpa only [integral_const, smul_eq_mul] using h

end PlasmaLean.Equilibrium.WindingError
