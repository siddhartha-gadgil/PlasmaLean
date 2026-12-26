/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ColdMantleCurrent
public import PlasmaLean.Design.ShieldedPulseEquilibrium
import Mathlib.Tactic

/-! # Time required by the pressure tensor of a maintained cold force-free current

The cold species are charged and massive, locally neutral, and relax toward
a common boosted momentum law at the same positive rate. A static magnetic
field and a vanishing electric field fix the conduction current by Ampère.
Time, magnetic field, total kinetic energy per volume and pressure use SI.
-/
public section
noncomputable section
namespace PlasmaLean.Design.ColdCurrentResidence
open Set

/-- The same particle supplies the energy bound for both pressure tensors.
Here the exact relativistic identity is p·v = K (1+1/γ). -/
theorem trace_bound {K trace invGamma : ℝ} (energy : 0 ≤ K)
    (speed : invGamma ∈ Icc (0 : ℝ) 1) (readout : trace = K * (1 + invGamma)) :
    |trace| ≤ 2 * K := by
  have pos : 0 ≤ trace := by rw [readout]; positivity [speed.1]
  rw [abs_of_nonneg pos]
  linarith only [readout, mul_le_mul_of_nonneg_left speed.2 energy]

/-- Streaming of the rotating pressure quadrupole is controlled for each
particle without a third-moment closure. The factor t is its positive γm. -/
theorem streaming_particle (a b z t c : ℝ) (mass : 0 ≤ t) (light : |b| ≤ c) :
    |2 * t * a * b * z| ≤ c * (t * (a^2 + b^2 + z^2)) := by
  have two : 2 * |a| * |z| ≤ a ^ 2 + b ^ 2 + z ^ 2 := by
    nlinarith only [sq_nonneg (|a| - |z|), sq_abs a, sq_abs z, sq_nonneg b]
  have hc := (abs_nonneg b).trans light
  have h := mul_le_mul light two (by positivity) hc
  have g := mul_le_mul_of_nonneg_left h mass
  simp only [abs_mul, abs_of_nonneg mass, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [g]

/-- In a right-handed frame b,a,n, the Lorentz force rotates the a,n plane.
Components da,dz are time derivatives of momentum under that force alone. -/
theorem quadrupole_gyro {q B va vz da dz : ℝ}
    (fa : da = q * B * vz) (fz : dz = -(q * B * va)) :
    2 * (vz * dz - va * da) = -4 * B * (q * va * vz) := by
  rw [fa, fz]; ring

/-- The Fourier current pairing fixes a velocity shear stress even when
the two species have arbitrary angular structure. An exactly uniform
guide has k=0 and is outside the cancellation. -/
theorem helical_shear {k B μ ν current shear : ℝ} (wave : k ≠ 0)
    (maxwell : μ * current = -k * B) (kinetic : k * shear = ν * current) :
    μ * shear = -ν * B := by
  apply mul_left_cancel₀ wave
  linear_combination μ * kinetic + ν * maxwell

/-- A cold stationary magnetic helix imposes a strictly positive derivative
of the volume mean Pzz−Paa at every instant it is maintained. -/
theorem nominal_rate {μ k B shear stream refresh dD U : ℝ}
    (mu : μ ∈ Ioc (0 : ℝ) 1.257e-6) (field : B = 5)
    (wave : |k| ≤ 2e-7) (cold : U ∈ Icc (0 : ℝ) 0.001)
    (ampere : μ * shear = -B)
    (transport : |stream| ≤ 2 * |k| * 3e8 * U)
    (bgk : |refresh| ≤ 4 * U) (moment : dD = -4 * B * shear + stream + refresh) :
    7.95e7 < dD := by
  have neg : 0 < -shear := by
    by_contra! h
    have := mul_nonneg mu.1.le (show 0 ≤ shear by linarith only [h])
    linarith only [this, ampere, field]
  have scaling := mul_le_mul_of_nonneg_right mu.2 neg.le
  have kU := mul_le_mul wave cold.2 cold.1 (by norm_num)
  linarith only [scaling, ampere, field, kU, cold.2, (abs_le.mp transport).1,
    (abs_le.mp bgk).1, moment, show -4 * B * shear = -20 * shear by rw [field]; ring]

/-- A bounded pressure anisotropy cannot absorb the required gyromotion
for 51 picoseconds. The time derivative is permitted to vary. -/
theorem helical_time_limit (D dD : ℝ → ℝ) {t : ℝ} (positive : 0 < t)
    (cont : ContinuousOn D (Icc 0 t))
    (der : ∀ u ∈ Ioo 0 t, HasDerivAt D (dD u) u)
    (rate : ∀ u ∈ Ioo 0 t, 7.95e7 < dD u)
    (first : |D 0| ≤ 0.002) (last : |D t| ≤ 0.002) : t < 5.04e-11 := by
  have gain := ShieldedPulseEquilibrium.momentum_growth D dD positive cont der rate
  rw [sub_zero] at gain
  linarith only [gain, (abs_le.mp first).1, (abs_le.mp last).2]

/-- The isotropic total pressure tensor of the compensated cold launch
starts with zero quadrupole, halving the available storage. -/
theorem isotropic_time_limit (D dD : ℝ → ℝ) {t : ℝ} (positive : 0 < t)
    (cont : ContinuousOn D (Icc 0 t))
    (der : ∀ u ∈ Ioo 0 t, HasDerivAt D (dD u) u)
    (rate : ∀ u ∈ Ioo 0 t, 7.95e7 < dD u)
    (first : D 0 = 0) (last : |D t| ≤ 0.002) : t < 2.52e-11 := by
  have gain := ShieldedPulseEquilibrium.momentum_growth D dD positive cont der rate
  rw [first, sub_zero, sub_zero] at gain
  linarith only [gain, (abs_le.mp last).2]

/-- Eliminate the unmeasured charge-weighted shear between the two moment
equations. The included drives allow electric and off-reference magnetic
forces on either measured moment. -/
theorem combined_moments {k B ν j shear dj dD chargeDrive pressureDrive : ℝ}
    (wave : k ≠ 0) (current : dj = k * shear - ν * j + chargeDrive)
    (quadrupole : dD = -4 * B * shear + pressureDrive) :
    dD + 4 * B / k * dj =
      -4 * B / k * ν * j + pressureDrive + 4 * B / k * chargeDrive := by
  rw [current, quadrupole]
  field_simp
  ring

/-- At a 1.5 s gate bound the integrated absolute deviation of the magnetic
and electric moment drives separately in the physical readout. With the
initial current on target, a mere relative tolerance below 59% cannot pay
the current budget when the residual drive costs at most 1 Pa/s on average. -/
theorem pulse_current_error {η scale increase work : ℝ} (magnet : 7.9e7 ≤ scale)
    (storage : increase ≤ 0.004 + scale * η) (drive : work ≤ 1.5)
    (integrated : 1.5 * scale * (1 - η) ≤ increase + work) : 0.59 < η := by
  by_contra! small
  have hscale : 0 ≤ scale := by linarith only [magnet]
  linarith only [magnet, storage, drive, integrated, mul_le_mul_of_nonneg_left small hscale]

/-- A local rotating quadratic test measures any trace-free symmetric shear
whose field-parallel diagonal is zero. In an orthonormal frame with B in
the z direction, L has entries t/(2B), −t/(2B), −s/(2B), v/B, −u/B.
The left-hand side is the contraction 2(Lw)·(w×B). -/
theorem gyro_inverse (x y z s t u v B : ℝ) (guide : B ≠ 0) :
    2 * ((t/(2*B)*x - s/(2*B)*y + v/B*z) * (B*y)
      + (-s/(2*B)*x - t/(2*B)*y - u/B*z) * (-B*x)) =
      s*(x^2-y^2) + 2*t*x*y + 2*u*x*z + 2*v*y*z := by
  field_simp; ring

/-- Remaining shear, current flux on the boundary and quadrupole flux enter
separately from streaming and relaxation. Every entry is a spatial moment
on the same cold volume. -/
theorem mantle_rate {ν currentSq r currentFlux momentFlux transport refresh rate
    leakage streamCost collisionCost : ℝ}
    (balance : rate = ν * currentSq + currentFlux - r - momentFlux + transport + refresh)
    (budget : |currentFlux| + |r| + |momentFlux| ≤ leakage)
    (stream : |transport| ≤ streamCost) (bgk : |refresh| ≤ collisionCost) :
    ν * currentSq - leakage - streamCost - collisionCost ≤ rate := by
  linarith only [balance, budget, neg_le_abs currentFlux, le_abs_self r, le_abs_self momentFlux,
    (abs_le.mp stream).1, (abs_le.mp bgk).1]

/-- The general three-dimensional test yields a finite-time exclusion as
soon as its measured rate floor times the gate exceeds its storage. -/
theorem mantle_time_limit (moment rate : ℝ → ℝ) {t floor stock : ℝ} (positive : 0 < t)
    (cont : ContinuousOn moment (Icc 0 t))
    (der : ∀ u ∈ Ioo 0 t, HasDerivAt moment (rate u) u)
    (drive : ∀ u ∈ Ioo 0 t, floor ≤ rate u)
    (first : |moment 0| ≤ stock) (last : |moment t| ≤ stock) : floor * t ≤ 2 * stock := by
  obtain ⟨u, hu, slope⟩ := exists_hasDerivAt_eq_slope moment rate positive cont der
  rw [sub_zero] at slope
  have gain := (le_div_iff₀ positive).mp ((drive u hu).trans_eq slope)
  linarith only [gain, (abs_le.mp first).1, (abs_le.mp last).2]

end PlasmaLean.Design.ColdCurrentResidence
