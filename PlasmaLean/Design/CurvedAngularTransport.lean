/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.PreparedHotPulse
import Mathlib.Tactic

/-! # Angular transport on a Euclidean toroidal field and its material trace -/

public section
noncomputable section
namespace PlasmaLean.Design.CurvedAngularTransport

open MeasureTheory

/-- The true Lorentz force of B=C eφ/R has no axial torque. Velocity and momentum
are proportional with the same relativistic coefficient in both directions. -/
theorem torque (x y px py vz a c q : ℝ) :
    (a * px) * py - (a * py) * px +
      x * (q * vz * (-c * y)) - y * (-(q * vz * (c * x))) = 0 := by ring

/-- A specular bounce changes axial angular momentum only by the azimuthal
component of the material normal. -/
theorem reflected_momentum (x y px py nx ny pn : ℝ) :
    x * (py - 2 * pn * ny) - y * (px - 2 * pn * nx) - (x * py - y * px) =
      -2 * pn * (x * ny - y * nx) := by ring

/-- Pairing a translated fourth difference with a polynomial kills its first
four moments and detects the quartic with a constant coefficient. -/
def stencil (f : ℝ → ℝ) (x d : ℝ) : ℝ :=
  f (x - 2*d) - 4*f (x-d) + 6*f x - 4*f (x+d) + f (x+2*d)

theorem stencil_moments (a b c d e x h : ℝ) :
    stencil (fun y => a + b*y + c*y^2 + d*y^3 + e*y^4) x h = 24 * e * h^4 := by
  unfold stencil
  ring

/-- Pointwise sign and size of the fourth derivative of the poloidal
incidence kernel, where s is its positive square root on the packet. -/
theorem fourth_kernel_bound {scale x s : ℝ} (positive : 0 < s) (bounded : s ≤ 1) :
    -3 * scale ^ 4 * (1 + 4 * (scale * x) ^ 2) / s ^ 7 ≤ -3 * scale ^ 4 := by
  apply (div_le_iff₀ (pow_pos positive 7)).mpr
  have hp : s ^ 7 ≤ 1 := pow_le_one₀ positive.le bounded
  have neg : -3 * scale ^ 4 ≤ 0 := by nlinarith only [show 0 ≤ scale ^ 4 by positivity]
  have h₁ := mul_le_mul_of_nonpos_left hp neg
  have h₂ := mul_nonneg (show 0 ≤ scale ^ 4 by positivity) (sq_nonneg (scale*x))
  nlinarith only [h₁, h₂]

/-- Change of canonical angular axis over an azimuthal circle. The given second
and fourth azimuthal moments are 1/2 and 3/8; the odd moments vanish. -/
def legendreFour (t : ℝ) : ℝ := (35*t^4 - 30*t^2 + 3) / 8

theorem rotated_fourth {t u b : ℝ} (radial : b ^ 2 = (1 - t ^ 2) * (1 - u ^ 2)) :
    (35*((t*u)^4 + 3*(t*u)^2*b^2 + 3*b^4/8) -
      30*((t*u)^2 + b^2/2) + 3)/8 = legendreFour t * legendreFour u := by
  unfold legendreFour
  rw [show b^4 = (b^2)^2 by ring, radial]
  ring

theorem legendre_gap (t : ℝ) :
    1 - legendreFour t = (5/8)*(1-t^2)*(1+7*t^2) := by
  unfold legendreFour
  ring

/-- A normalized L² mismatch large enough to account for its fourth-harmonic
projection. This also checks the precise coefficient in the material test. -/
theorem reflection_floor {loss amplitude mismatch : ℝ} (pos : 0 < loss)
    (projection : 2 * amplitude * loss ≤ mismatch * Real.sqrt (2 * loss / 9)) :
    3 * amplitude * Real.sqrt (2*loss) ≤ mismatch := by
  have sq₂ := Real.sq_sqrt (show 0 ≤ 2*loss by positivity)
  have hroot : Real.sqrt (2 * loss / 9) = Real.sqrt (2*loss)/3 := by
    rw [Real.sqrt_div (by positivity)]
    norm_num
  rw [hroot] at projection
  have hp : 0 < Real.sqrt (2*loss) := Real.sqrt_pos.mpr (by positivity)
  apply le_of_mul_le_mul_right _ hp
  calc
    3 * amplitude * Real.sqrt (2*loss) * Real.sqrt (2*loss) =
        3 * amplitude * Real.sqrt (2*loss) ^ 2 := by ring
    _ = 6 * amplitude * loss := by rw [sq₂]; ring
    _ ≤ mismatch * Real.sqrt (2*loss) := by linarith

/-- Angularly resolved moment obstruction on each radial shell. Uniform
second moment and zero dipole force at least 1/6 in one-way angular weight.
This constant is sharp even if the full second tensor is required. -/
theorem shell_incidence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : X → ℝ) (hu : Integrable u μ) (hs : Integrable (fun x => u x ^ 2) μ)
    (hi : Integrable (fun x => max (u x) 0) μ) (unit : ∀ᵐ x ∂μ, |u x| ≤ 1)
    (dipole : ∫ x, u x ∂μ = 0) {mass : ℝ}
    (second : ∫ x, u x ^ 2 ∂μ = mass / 3) :
    mass/6 ≤ ∫ x, max (u x) 0 ∂μ := by
  have point : ∀ᵐ x ∂μ, u x ^ 2 + u x ≤ 2 * max (u x) 0 := by
    filter_upwards [unit] with x hx
    rcases le_total (u x) 0 with h | h
    · rw [max_eq_right h]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg h
        (show 0 ≤ u x + 1 by linarith [(abs_le.mp hx).1])]
    · rw [max_eq_left h]
      nlinarith only [mul_nonneg h (show 0 ≤ 1 - u x by linarith [(abs_le.mp hx).2])]
  have comp := integral_mono_ae (hs.add hu) (hi.const_mul 2) point
  change (∫ x, u x ^ 2 + u x ∂μ) ≤ ∫ x, 2 * max (u x) 0 ∂μ at comp
  rw [integral_add hs hu, integral_const_mul, second, dipole] at comp
  linarith

theorem curved_material_signal {flux : ℝ}
    (bound : (1 / 2 : ℝ) * 0.22 * 5e19 * 3.8e-7 * 3.2e6 *
      0.99 ^ 5 / (6.29 * 1944) ≤ flux) : 5e14 < flux := by linarith

theorem shaped_material_floor {Q actual : ℝ}
    (nominal : 8e12 < Q) (angular : 2 * Q / 3 ≤ actual) : 5.33e12 < actual := by
  linarith

/-- An integrated angular witness may use the kinetic-energy times speed
measure on species momenta and actual material area. Only the measured low
moments and the readout comparison enter this operating-contract exclusion. -/
theorem no_hot_angular_wall {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {spec : Contract.PulseSpec} {history : Contract.PulseHistory spec.duration}
    {t nominal : ℝ} (time : t ∈ Set.Icc 0 spec.duration)
    (cap : (spec.wallFluxLimit : ℝ) ≤ 600) (hot : 8e12 < nominal)
    (u : X → ℝ) (hu : Integrable u μ) (hs : Integrable (fun x => u x ^ 2) μ)
    (hi : Integrable (fun x => max (u x) 0) μ) (unit : ∀ᵐ x ∂μ, |u x| ≤ 1)
    (dipole : ∫ x, u x ∂μ = 0) (second : ∫ x, u x ^ 2 ∂μ = (4 * nominal) / 3)
    (readout : (∫ x, max (u x) 0 ∂μ) ≤ history.wallHeatFlux t) :
    ¬ Contract.FinitePulsePerformance spec history := by
  intro perf
  have bound := shell_incidence u hu hs hi unit dipole second
  have lim := (perf.maintained.2.wall t time).2.2
  linarith

end PlasmaLean.Design.CurvedAngularTransport
