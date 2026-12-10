/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.WindingError
public import PlasmaLean.Theory.Kinetic.SheetCurrent
public import PlasmaLean.Theory.Kinetic.FullOrbitPulse
import all PlasmaLean.Theory.Equilibrium.WindingError

/-!
# Carrier current at a pressure-bearing magnetic discontinuity

The finite-pressure surfaces require a nonzero local current even when their
integrated toroidal current can be arbitrarily small. The estimates here use
the actual one-sided magnetic strengths in SI units.
-/
public section
noncomputable section
namespace PlasmaLean.Design.PressureSheetCarriers

open Fields Equilibrium.WindingError MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-- Surface-current magnitude for two tangent fields and an outward unit normal. -/
theorem current_density_norm {μ : ℝ} (hμ : 0 < μ) (n V H : Space) (hn : ‖n‖ = 1)
    (hv : ⟪n, V⟫ = 0) (hh : ⟪n, H⟫ = 0) : ‖currentDensity μ n V H‖ = ‖V - H‖ / μ := by
  have h := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two n (V - H)).1
    (by rw [inner_sub_right, hv, hh, sub_self])
  rw [currentDensity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ),
    cross, InnerProductGeometry.norm_ofLp_crossProduct, h, Real.sin_pi_div_two, hn]
  ring

/-- Pressure per magnetic field has the units of surface current.
The estimate is independent of the sign and magnitude of the meridional period. -/
theorem pressure_current_floor {μ p Bmax : ℝ} (hμ : 0 < μ) (hcap : 0 < Bmax)
    (n V H : Space) (hn : ‖n‖ = 1) (hv : ⟪n, V⟫ = 0) (hh : ⟪n, H⟫ = 0)
    (hj : ‖V‖ ^ 2 - ‖H‖ ^ 2 = 2 * μ * p) (hV : ‖V‖ ≤ Bmax) (hH : ‖H‖ ≤ Bmax) :
    p / Bmax ≤ ‖currentDensity μ n V H‖ := by
  rw [current_density_norm hμ n V H hn hv hh, div_le_div_iff₀ hcap hμ]
  have hdiff := norm_sub_norm_le V H
  have hprod := mul_le_mul hdiff (add_le_add hV hH) (add_nonneg (norm_nonneg V) (norm_nonneg H))
    (norm_nonneg (V - H))
  nlinarith only [hprod, hj]

/-- Any finite-width regularization with a carrier-current ceiling and a
specified impulse error must have enough integrated current across the layer.
Here `error` is a surface-current allowance (A/m), already including any
curvature, tangential curl and displacement-current contributions. -/
theorem layer_width_floor {p Bmax sheet error Jmax width : ℝ}
    (hJ : 0 < Jmax) (hf : p / Bmax ≤ sheet) (hl : sheet ≤ error + Jmax * width) :
    (p / Bmax - error) / Jmax ≤ width := by
  apply (div_le_iff₀ hJ).mpr
  linarith only [le_trans hf hl, mul_comm Jmax width]

/-- A finite observation interval permits a field error and endpoint
displacement. The remaining impulse must be carried by actual particles.
The directional surface test must independently certify `hload`. -/
theorem pulse_carrier_cost {p Bmax load T err drift disp weight energy : ℝ}
    (hT : 0 ≤ T) (hload : p / Bmax ≤ load) (hAmp : T * load ≤ err + drift + disp)
    (hmom : drift ^ 2 ≤ weight * (2 * energy)) :
    max 0 (T * (p / Bmax) - err - disp) ^ 2 ≤ weight * (2 * energy) :=
  SheetCurrent.pulse_current_cost
    ((mul_le_mul_of_nonneg_left hload hT).trans hAmp) hmom

/-- With a four-metre reference minor radius the marked outer plasma has a
large enough protected subtube for the 16-second thermal-launch excursion.
The field-error and Maxwellian-tail inputs refer to the existing launch model. -/
theorem outer_core_excursion_margin {radius width speed err drift : ℝ}
    (hR : 0.5216 ≤ radius) (hw : width ≤ 0.01660) (hv : speed ≤ 3e8)
    (he : err ≤ 1e-13) (he0 : 0 ≤ err) (hd : drift ≤ 0.000022) :
    2 * width + 16 * (speed * err + drift) < (0.999 - 0.980) * (4 * radius) := by
  have h := Kinetic.FullOrbitPulse.sixteen_second_heat_margin hw hv he he0 hd
  linarith

/-- Volume fractions of independent births and kinetic-energy tails give
separate conservative budgets for particles and initial energy. -/
theorem launch_retention {volumeFraction numberTail energyTail : ℝ}
    (hg : (0.980 / 1.001 : ℝ) ^ 2 ≤ volumeFraction)
    (hn : numberTail ≤ 0.001211) (he : energyTail ≤ 0.004916) :
    0.9573 < volumeFraction * (1 - numberTail) ∧
    0.9537 < volumeFraction * (1 - energyTail) := by
  constructor
  · calc
      _ < (0.980 / 1.001 : ℝ) ^ 2 * (1 - 0.001211) := by norm_num
      _ ≤ _ := mul_le_mul hg (by linarith only [hn]) (by norm_num)
        ((sq_nonneg _).trans hg)
  · calc
      _ < (0.980 / 1.001 : ℝ) ^ 2 * (1 - 0.004916) := by norm_num
      _ ≤ _ := mul_le_mul hg (by linarith only [he]) (by norm_num)
        ((sq_nonneg _).trans hg)

end PlasmaLean.Design.PressureSheetCarriers
