/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwell

/-! # Physical length, magnetic scale and pressure at release -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}

namespace LaunchSI

/-- The extra scaling changes both the clock and the three lengths by a². -/
def size (a Λ : ℝ) := a^2 * (SI.light*Λ)

def strength (a : ℝ) := magneticUnit Gyro.epsVac / a

/-- Applied to each reference ampere, for both winding and period current. -/
def factor (a Λ : ℝ) := size a Λ / magneticUnit (Gyro.epsVac/a^2)

theorem size_pos (ha : 0 < a) (pl : 0 < Λ) : 0 < size a Λ :=
  mul_pos (pow_pos ha _) (mul_pos light_pos pl)

theorem strength_pos (ha : 0 < a) : 0 < strength a :=
  div_pos (magnetic_positive Gyro.eps_pos) ha

theorem effective_pos (ha : 0 < a) : 0 < Gyro.epsVac / a^2 :=
  div_pos Gyro.eps_pos (pow_pos ha _)

theorem factor_pos (ha : 0 < a) (pl : 0 < Λ) : 0 < factor a Λ :=
  div_pos (size_pos ha pl) (magnetic_positive (effective_pos ha))

theorem unit_eq (ha : 0 < a) :
    magneticUnit (Gyro.epsVac / a^2) = a * magneticUnit Gyro.epsVac := by
  unfold magneticUnit electricUnit
  rw [show 10^20 * Fusion.keV / (Gyro.epsVac / a^2) = a^2*(10^20 * Fusion.keV / Gyro.epsVac)
    by rw [div_div_eq_mul_div]; ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  ring

theorem strength_eq (ha : 0 < a) : (a^2)⁻¹ * magneticUnit (Gyro.epsVac/a^2) = strength a := by
  rw [unit_eq ha,strength]
  field_simp

theorem permeability_eq :
    permeability (Gyro.epsVac/a^2) = a^2 * permeability Gyro.epsVac := by
  unfold permeability
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- Relative to the run at the effective permittivity, current increases by
a². Relative to the undiluted SI winding at the same Λ, it increases by a. -/
theorem factor_eq (ha : 0 < a) (Λ : ℝ) :
    factor a Λ = a^2 * (SI.light*Λ / magneticUnit (Gyro.epsVac/a^2)) ∧
    factor a Λ = a * (SI.light*Λ / magneticUnit Gyro.epsVac) := by
  unfold factor size
  constructor
  · ring
  rw [unit_eq ha]
  have := magnetic_positive Gyro.eps_pos
  field_simp

theorem back_eq (a Λ : ℝ) (z : Space) :
    Dilation.back (SI.light*Λ) ((a^2)⁻¹ • z) = Dilation.back (size a Λ) z := by
  simp only [Dilation.back,size,mul_inv_rev,smul_smul]

theorem vessel_eq (a Λ : ℝ) (W : Set Space) :
    DiluteMaxwell.vessel a Λ W = Dilation.back (size a Λ) ⁻¹' W := by
  ext z
  change Dilation.back (SI.light*Λ) ((a^2)⁻¹ • z) ∈ W ↔ _
  rw [back_eq]
  rfl

end LaunchSI
open LaunchSI

def launchField (d : Device τ b) (a Λ : ℝ) :=
  LaunchSI.strength a • (d.v.field d.H ∘ Dilation.back (size a Λ))

def launchPressure (d : Device τ b) (a Λ : ℝ) :=
  (a^2)⁻¹ • (d.v.pressure 512696.52288 461426.870592 ∘ Dilation.back (size a Λ))

def incidentField (d : Device τ b) (a Λ : ℝ) :=
  LaunchSI.strength a • (d.H ∘ Dilation.back (size a Λ))

variable {tol : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol}

theorem canonical_release (ha : 0 < a) (k : r.Canonical) :
    DiluteMaxwell.electric a r 0 = 0 ∧
    DiluteMaxwell.magnetic a r 0 = d.launchField a Λ := by
  constructor
  · ext z
    simp [DiluteMaxwell.electric,DiluteMaxwell.rescale,k.1]
  funext z
  simp only [DiluteMaxwell.magnetic,DiluteMaxwell.rescale,zero_div,k.2,Pi.smul_apply,
    smul_smul,strength_eq ha,Function.comp_apply,back_eq,launchField]

/-- Arbitrary representatives have the same physical initial field almost
everywhere in the vessel. No trace assertion follows from this lemma. -/
theorem release_ae (ha : 0 < a)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol) :
    ∀ᵐ z, z ∈ DiluteMaxwell.vessel a Λ d.W →
      DiluteMaxwell.electric a r 0 z = 0 ∧ DiluteMaxwell.magnetic a r 0 z = d.launchField a Λ z := by
  have m := Measure.quasiMeasurePreserving_smul (volume : Measure Space)
    (inv_ne_zero (pow_pos ha 2).ne')
  filter_upwards [m.ae r.initial] with z h hz
  obtain ⟨f,g⟩ := h hz
  simp only [DiluteMaxwell.electric,DiluteMaxwell.magnetic,DiluteMaxwell.rescale,
    zero_div,f,g,smul_zero,launchField,Pi.smul_apply,smul_smul,strength_eq ha,Function.comp_apply,
    back_eq,and_self]

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
