/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ReturningTraceGap
import Mathlib.Tactic

/-! # Testing a positive boundary floor on returning electron flights -/

public section
namespace PlasmaLean.Design.ReturningThermalFloor

open MeasureTheory

/-- Multiplying the positive target gain by its exact survival prices the
optical depth even when both endpoint observations have uncertainty. -/
theorem floor_tolerance {level margin minus plus A : ℝ} (positive : 0 ≤ A)
    (uncertainty : 0 ≤ minus)
    (duhamel : Real.exp (-A) * (level - minus) +
      (1 - Real.exp (-A)) * (level + margin) ≤ level + plus) :
    (1 - Real.exp (-A)) * margin ≤ plus + minus := by
  have survival : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith only [duhamel, mul_le_mul_of_nonneg_right survival uncertainty]

/-- Observing the same radial floor after a first return excludes any
positive dose if the true target strictly exceeds it along the flight. -/
theorem zero_dose {level margin A : ℝ} (positive : 0 ≤ A) (excess : 0 < margin)
    (duhamel : Real.exp (-A) * level +
      (1 - Real.exp (-A)) * (level + margin) ≤ level) : A = 0 := by
  by_contra h
  have dec : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (by
    have := lt_of_le_of_ne positive (Ne.symm h)
    linarith)
  linarith only [duhamel, mul_pos (sub_pos.mpr dec) excess]

/-- A positive measure of visible momentum directions above each gas
point turns first-return dose measurements into an almost-everywhere
statement throughout an open bulk collar. The occupation comparison is
the Liouville change of variables for the selected first-return family. -/
theorem zero_rate_in_collar {X Γ : Type*} [MeasurableSpace X] [MeasurableSpace Γ]
    {μ : Measure X} {σ : Measure Γ} {rate weight : X → ℝ}
    {dose floorLevel margin : Γ → ℝ} (positive : 0 ≤ᵐ[μ] rate)
    (visible : ∀ᵐ x ∂μ, 0 < weight x)
    (finite : Integrable (fun x => rate x * weight x) μ)
    (occupancy : (∫ x, rate x * weight x ∂μ) ≤ ∫ γ, dose γ ∂σ)
    (optical : ∀ᵐ γ ∂σ, 0 ≤ dose γ) (excess : ∀ᵐ γ ∂σ, 0 < margin γ)
    (observed : ∀ᵐ γ ∂σ, Real.exp (-(dose γ)) * floorLevel γ +
      (1 - Real.exp (-(dose γ))) * (floorLevel γ + margin γ) ≤ floorLevel γ) :
    ∀ᵐ x ∂μ, rate x = 0 := by
  have noDose : dose =ᵐ[σ] fun _ => 0 := by
    filter_upwards [optical, excess, observed] with γ hγ hgap hend
    exact zero_dose hγ hgap hend
  rw [integral_congr_ae noDose, integral_zero] at occupancy
  exact ReturningTraceGap.no_refresh_of_empty_band rate weight positive visible finite occupancy

/-- The N-416 spectral comparison in units of the 600 eV partition.
The matched reference may itself be as cold as 24 eV. -/
theorem spectral_margin {background current : ℝ} (upper : background ≤ 3 * 125)
    (lower : Real.exp (-417) / 1.003 ≤ current) :
    (Real.exp (-417) / 1000) * background < current := by
  have lo := Real.exp_pos (-417)
  calc
    _ ≤ (Real.exp (-417) / 1000) * (3 * 125) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = Real.exp (-417) * (375 / 1000) := by ring
    _ < Real.exp (-417) * (1 / 1.003) :=
      mul_lt_mul_of_pos_left (by norm_num) lo
    _ ≤ current := by simpa only [mul_one_div] using lower

/-- The same time-independent positive radial background on the uncut
high band cancels in a comparison of the two endpoints of a flight. -/
theorem no_lossless_repaired_return {δ floorLevel old warm scale start finish : ℝ}
    (fraction : δ < 1) (levelDrop : warm < old) (increasing : start < finish)
    (scalePos : 0 < scale)
    (transport : δ * floorLevel + (1 - δ) * scale * ((1 - start) * old + start * warm) ≤
      δ * floorLevel + (1 - δ) * scale * ((1 - finish) * old + finish * warm)) : False := by
  have gap := mul_pos (mul_pos (sub_pos.mpr fraction) scalePos)
    (mul_pos (sub_pos.mpr increasing) (sub_pos.mpr levelDrop))
  linarith only [transport, gap]

/-- At a heat-admissible background fraction the N-416 20--160 eV
common target exceeds the uncut off-belt background by a macroscopic
fraction of its 600 eV reference phase density. -/
theorem moderate_energy_margin {δ target reference : ℝ} (nonneg : 0 ≤ δ)
    (incident : 7.7025e9 * δ ≤ 600) (upper : reference ≤ 375)
    (lower : 0.75 ≤ target) : 0.74997 < target - δ * reference := by
  have h := mul_le_mul_of_nonneg_left upper nonneg
  linarith only [incident, lower, h]

/-- A gas containing only low-momentum particles and a thermal upper
tail cannot account for the launch energy at the measured pressure. -/
theorem high_population_required {u pressure defect : ℝ}
    (stock : 149.8 < u) (launch : pressure = 50)
    (thermal : defect ≤ 0.037) (tailOnly : u - 2 * pressure ≤ defect) : False := by
  linarith

/-- For the moderate-energy probe, the wall normal cosine squared
stays between strict transverse margins all the way to one nanometre. -/
theorem detector_angle {mu depth radius wallCosSq : ℝ}
    (low : 0.095 ≤ mu) (high : mu ≤ 0.105)
    (small : depth ≤ 1e-9) (size : 7e-6 ≤ radius)
    (gain : mu ^ 2 ≤ wallCosSq) (bend : wallCosSq ≤ mu ^ 2 + 2 * depth / radius) :
    0.09 ^ 2 < wallCosSq ∧ wallCosSq < 0.11 ^ 2 := by
  have lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.095) low 2
  have hi := pow_le_pow_left₀ (by linarith : 0 ≤ mu) high 2
  have curvature : 2 * depth / radius ≤ 2e-9 / (7e-6 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < radius)).mpr
    linarith
  constructor <;> linarith

/-- At the permitted absolute strip width both the arclength and
maximum depth of the selected planar high return are inside the
positive-volume probe collar. -/
theorem high_return_size {normal radius chargeField arc depth : ℝ}
    (strip : normal ≤ 5 * 1.92e-27) (positive : 0 ≤ normal)
    (heavy : 2.7e-19 ≤ radius) (field : 7.8e-19 ≤ chargeField)
    (lengthBound : arc * chargeField ≤ 2.1 * normal)
    (depthBound : depth * (chargeField * radius) ≤ normal ^ 2) :
    arc < 30e-9 ∧ depth < 1e-9 := by
  have product := mul_le_mul field heavy (by norm_num) (by linarith)
  have square := pow_le_pow_left₀ positive strip 2
  constructor
  · by_contra! h
    have bad := mul_le_mul h field (by norm_num) (by linarith)
    linarith only [bad, lengthBound, strip]
  · by_contra! h
    have bad := mul_le_mul h product (by norm_num) (by linarith)
    linarith only [bad, depthBound, square]

end PlasmaLean.Design.ReturningThermalFloor
