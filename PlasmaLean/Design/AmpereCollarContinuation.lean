/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.TransverseWallPopulation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Continuing a population of transverse streams with its magnetic self-field

The graph chain rule, stream current continuity and propagation of the
remaining Ampère constraint enter the analytic collar construction. At the
material, the scalar pressure of a specular even population vanishing at
grazing obeys a separate curvature identity.
-/

public section
noncomputable section

namespace PlasmaLean.Design.AmpereCollarContinuation

open MeasureTheory Set

/-- A three-dimensional physical vector in Cartesian coordinates. -/
abbrev Vec := Fin 3 → ℝ

/-- On a stream graph the derivative of a test function along its spatial
momentum is precisely its phase-space transport, with the measured turn. -/
theorem graph_transport (U : Vec → Vec) (test : Vec × Vec → ℝ) (x turn : Vec)
    (smooth : DifferentiableAt ℝ U x) (probe : DifferentiableAt ℝ test (x, U x))
    (momentum : fderiv ℝ U x (U x) = turn) :
    fderiv ℝ (fun y => test (y, U y)) x (U x) =
      fderiv ℝ test (x, U x) (U x, turn) := by
  have graph := (hasFDerivAt_id x).prodMk smooth.hasFDerivAt
  have composed := probe.hasFDerivAt.comp x graph
  change HasFDerivAt (fun y => test (y, U y)) _ x at composed
  rw [composed.fderiv]
  simp [ContinuousLinearMap.comp_apply, momentum]

/-- Coordinate solution for each normal momentum derivative when the
material momentum is transverse. -/
theorem stream_normal_equation {u tangent turn : ℝ} (transverse : u ≠ 0) :
    u * ((turn - tangent) / u) + tangent = turn := by field_simp; ring

/-- The charge current of one positive stream and its reversed electrons
has divergence zero when its number flux is conserved and its mass weight
is constant along the magnetic orbit. -/
theorem stream_current_conservation {a weight divU dirA dirWeight : ℝ}
    (number : dirA + a * divU = 0) (magnetic : dirWeight = 0) :
    dirA * weight + a * dirWeight + a * weight * divU = 0 := by
  rw [magnetic]
  linear_combination weight * number

/-- An infinitesimal spatial phase-volume Jacobian and the transported
number density satisfy the same continuity equation along a stream. -/
theorem density_per_phase_volume {a jac divU dirA dirJac : ℝ}
    (number : dirA = -a * divU) (volume : dirJac = -jac * divU) :
    (dirA * jac - a * dirJac) / jac ^ 2 = 0 := by rw [number, volume]; ring

/-- With the tangential Ampère equations solved, closedness of the current
two-form makes the normal derivative of its remaining curl residual zero.
The three mixed derivatives are components of the same smooth fields. -/
theorem ampere_residual_derivative {μ d₁Jₛ₂ d₂Jₛ₁ dₛJ₁₂
    d₁dₛB₂ d₂dₛB₁ mixed : ℝ}
    (first : d₁dₛB₂ = mixed + μ * d₁Jₛ₂)
    (second : d₂dₛB₁ = mixed + μ * d₂Jₛ₁)
    (closed : dₛJ₁₂ - d₁Jₛ₂ + d₂Jₛ₁ = 0) :
    d₁dₛB₂ - d₂dₛB₁ - μ * dₛJ₁₂ = 0 := by
  rw [first, second]
  linear_combination -μ * closed

/-- The initially satisfied normal Ampère law then holds throughout the
common collar, in either orientation of the signed normal distance. -/
theorem ampere_on_collar {residual : ℝ → ℝ} {s : ℝ} (initial : residual 0 = 0)
    (normal : ∀ t ∈ uIcc 0 s, HasDerivAt residual 0 t) : residual s = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt normal
    (intervalIntegrable_const (c := (0 : ℝ)))
  simpa [initial] using h.symm

/-- In a geodesic principal tangent frame the rotation of each normal-tangent
plane contributes minus its principal curvature times 1 + w²/u². -/
theorem principal_rotation {u w k : ℝ} (away : u ≠ 0) :
    ((-k * u) * u - w * (k * w)) / u ^ 2 = -k * (1 + (w / u) ^ 2) :=
  TransverseWallPopulation.slope_of_pitch away

/-- Smooth extension of the rotation operator applied to the weighted wall
spectrum u²h, multiplied by the tangential-to-normal momentum ratio. -/
def rotatedTrace (h : TransverseWallPopulation.Plane → ℝ) (p : TransverseWallPopulation.Plane) :
    ℝ := p 1 * (2 * p 1 * h p + p 0 * (p 1 * fderiv ℝ h p (Pi.single 0 1) -
      p 0 * fderiv ℝ h p (Pi.single 1 1)))

/-- Each principal curvature rotates a normal-tangent momentum plane.
After actual momentum-box integration its effect on the scalar pressure is
minus the curvature times the sum of the base and angular moments. -/
theorem integrated_pressure_rotation (a b : TransverseWallPopulation.Plane) (box : a ≤ b)
    (h : TransverseWallPopulation.Plane → ℝ) (k : ℝ) (smooth : Differentiable ℝ h)
    (boundary : ∀ p i, p i = a i ∨ p i = b i → h p = 0)
    (divFinite : IntegrableOn (fun x => ∑ i : Fin 2,
      fderiv ℝ (TransverseWallPopulation.pitchFlux h i) x (Pi.single i 1)) (Icc a b))
    (rotation : IntegrableOn (rotatedTrace h) (Icc a b))
    (weight : IntegrableOn (fun p => ((p 0) ^ 2 + (p 1) ^ 2) * h p) (Icc a b)) :
    (∫ p in Icc a b, -k * rotatedTrace h p) =
      -k * ∫ p in Icc a b, ((p 0) ^ 2 + (p 1) ^ 2) * h p := by
  have hzero := TransverseWallPopulation.integrated_pitchFlux a b box h smooth boundary divFinite
  change (∫ p in Icc a b, rotatedTrace h p - ((p 0) ^ 2 + (p 1) ^ 2) * h p) = 0 at hzero
  rw [integral_sub rotation weight, sub_eq_zero] at hzero
  rw [integral_const_mul, hzero]

/-- One nonnegative weighted phase measure may include the species sum.
The additional pitch-sensitive curvature term can only increase the size
of the negative pressure derivative on a convex patch. -/
theorem curvature_pressure_drop {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (weight u w z : X → ℝ) {k₁ k₂ derivative P : ℝ} (h₁ : 0 ≤ k₁) (h₂ : 0 ≤ k₂)
    (nonnegative : ∀ᵐ x ∂ν, 0 ≤ weight x)
    (physical : derivative = -(k₁ + k₂) * P -
      ∫ x, weight x * (k₁ * (w x / u x) ^ 2 + k₂ * (z x / u x) ^ 2) ∂ν) :
    derivative ≤ -(k₁ + k₂) * P := by
  have pos : 0 ≤ ∫ x, weight x * (k₁ * (w x / u x) ^ 2 + k₂ * (z x / u x) ^ 2) ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [nonnegative] with x hx
    exact mul_nonneg hx (add_nonneg (mul_nonneg h₁ (sq_nonneg _)) (mul_nonneg h₂ (sq_nonneg _)))
  linarith only [physical, pos]

/-- The normalized outward scalar-force defect in the sufficiently weak
original shaped wall family. Its current is zero at the material. -/
theorem shaped_scalar_force {length meanCurvature derivative : ℝ} (scale : 0 < length)
    (geometry : 0.9 < length * meanCurvature)
    (load : derivative ≤ -meanCurvature * 480652.9902) :
    432587 < -length * derivative := by
  have h := mul_le_mul_of_nonneg_left load scale.le
  nlinarith only [geometry, h]

/-- A positive pressure and positive summed curvature exclude scalar
magnetostatic balance at a current-free point with the measured pressure jet. -/
theorem no_scalar_balance {P curvature derivative normalForce : ℝ}
    (pressure : 0 < P) (elliptic : 0 < curvature)
    (measured : derivative ≤ -curvature * P) (wallCurrent : normalForce = 0)
    (C4 : derivative = normalForce) : False := by
  nlinarith only [mul_pos elliptic pressure, measured, wallCurrent, C4]

end PlasmaLean.Design.AmpereCollarContinuation
