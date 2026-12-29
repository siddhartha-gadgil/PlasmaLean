/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteScaling

/-! # Initial photon debit on the physical volume -/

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

open Conduction PhotonCost
open scoped Pointwise

variable {τ b ρ Λ M a : ℝ} {d : Device τ b} {G : Space → ℝ}

/-- Brightness producing w keV per initial electron at density 10²⁰/a². -/
def diluteColour (d : Device τ b) (a ρ w : ℝ) :=
  Hue.shift a (colour d Gyro.epsVac ρ w)

theorem dilute_shade (ha : 0 < a) (w : ℝ) :
    d.diluteColour a ρ w =
      Hue.shade (firstMode d Gyro.epsVac ρ / a) (lastMode d Gyro.epsVac ρ / a)
        (w/loadFactor d Gyro.epsVac ρ) := Hue.shade_shift ha _ _ _

theorem dilute_stock (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G) (w : ℝ) :
    Hue.perElectron a (d.diluteColour a ρ w) = w :=
  (Hue.stock_shift ha _).trans (colour_stock env w)

/-- Photon energy at physical coordinates. PhotonCost.debit uses
the fixed 10²⁰ convention, hence takes the unnormalized mode integral. -/
def diluteDebit (d : Device τ b) (a ρ Λ : ℝ) (q : Space → ℝ) (D : Set Space) :=
  PhotonCost.debit (Dilation.back (a^2) ⁻¹' axisTube ρ Λ)
    (fun z => stock (d.diluteColour a ρ (q (Dilation.back (a^2) z))))
    (Dilation.back (a^2) ⁻¹' D)

theorem dilute_volume (ha : 0 < a) (D : Set Space) (f : Space → ℝ) :
    (∫ z in Dilation.back (a^2) ⁻¹' D, f (Dilation.back (a^2) z)) =
      a^6 * ∫ z in D, f z := by
  have s : Function.Surjective (Dilation.back (a^2)) :=
    fun z => ⟨a^2 • z,inv_smul_smul₀ (by positivity) z⟩
  have e : ((a^2)⁻¹:ℝ) • (Dilation.back (a^2) ⁻¹' D) = D := Set.image_preimage_eq D s
  unfold Dilation.back at *
  rw [Measure.setIntegral_comp_smul volume f _ (by positivity),e,smul_eq_mul,
    abs_of_pos (by positivity)]
  simp [Space,← pow_mul]

theorem dilute_debit (ha : 0 < a) (env : MagneticEnvelope d Gyro.epsVac ρ Λ M G)
    (q : Space → ℝ) (D : Set Space) :
    d.diluteDebit a ρ Λ q D = a^4 * PhotonCost.debit (axisTube ρ Λ) q D := by
  let f := photonDensity (axisTube ρ Λ) q
  have e (z : Space) : photonDensity (Dilation.back (a^2) ⁻¹' axisTube ρ Λ)
      (fun z => stock (d.diluteColour a ρ (q (Dilation.back (a^2) z)))) z =
      (a^2)⁻¹ * f (Dilation.back (a^2) z) := by
    unfold f photonDensity
    by_cases h : Dilation.back (a^2) z ∈ axisTube ρ Λ
    · rw [indicator_of_mem (show z ∈ Dilation.back (a^2) ⁻¹' axisTube ρ Λ from h),
        indicator_of_mem h]
      have eq := dilute_stock ha env (q (Dilation.back (a^2) z))
      unfold Hue.perElectron at eq
      field_simp
      linear_combination Fusion.keV * eq
    rw [indicator_of_notMem (show z ∉ Dilation.back (a^2) ⁻¹' axisTube ρ Λ from h),
      indicator_of_notMem h]
    ring
  unfold diluteDebit PhotonCost.debit
  simp_rw [e]
  rw [integral_const_mul,dilute_volume ha]
  change (a^2)⁻¹ * (a^6 * ∫ z in D, f z) = a^4 * ∫ z in D, f z
  field_simp

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
