/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.ToroidalTransverseVirial
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Toroidal cut flux from the period on whole laboratory circles

Angle uses its probability measure and area is physical meridional area
restricted to a fixed common part of every outer-gap cross section.
The field component is measured in the unit toroidal direction. -/

public section
noncomputable section

namespace PlasmaLean.Equilibrium.SectionFlux

open MeasureTheory Set

/-- Split the gap cut at each angle. Fubini turns the common-area
contribution into a measured angular mean on each full spatial circle.
The cut is constant by divergence freedom and tangency on its two walls. -/
theorem section_identity {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y]
    (angles : Measure S) [IsProbabilityMeasure angles] (area : Measure Y) [SFinite area]
    (field : S → Y → ℝ) (fringe : S → ℝ) (circle : Y → ℝ) (flux : ℝ)
    (bulk : Integrable (Function.uncurry field) (angles.prod area))
    (edge : Integrable fringe angles)
    (cuts : ∀ᵐ s ∂angles, (∫ y, field s y ∂area) + fringe s = flux)
    (loops : ∀ᵐ y ∂area, (∫ s, field s y ∂angles) = circle y) :
    flux = (∫ y, circle y ∂area) + ∫ s, fringe s ∂angles := by
  have hi : Integrable (fun s => ∫ y, field s y ∂area) angles := bulk.integral_prod_left
  have hc := integral_congr_ae cuts
  rw [integral_add hi edge, integral_integral_swap bulk, integral_congr_ae loops,
    integral_const] at hc
  simpa [Measure.real] using hc.symm

/-- A uniform bound on the excess toroidal field in the varying pieces
of a section bounds their mean flux, allowing signed field differences. -/
theorem fringe_upper {S : Type*} [MeasurableSpace S] (angles : Measure S)
    (fringe size : S → ℝ) {limit : ℝ} (ie : Integrable fringe angles)
    (ia : Integrable size angles) (bounded : ∀ᵐ s ∂angles, fringe s ≤ limit * size s) :
    (∫ s, fringe s ∂angles) ≤ limit * ∫ s, size s ∂angles := by
  have h := integral_mono_ae ie (ia.const_mul limit) bounded
  rwa [integral_const_mul] at h

/-- Finite excursions of the outer mark and the vessel leave a common
ring. All lengths are divided by the reference minor radius, and areas
by π times its square. The enclosure only needs the indicated ranges. -/
theorem common_ring_geometry {A η : ℝ} (ha : 1 / 2 ≤ A) (hA : A ≤ 17 / 32)
    (he : 0 ≤ η) (hη : η ≤ 1 / 4000) :
    4 * η * (1 + A) ≤ (A - η) ^ 2 / 120 ∧
    1 - A ^ 2 ≤ (25 / 8) * (A - η) ^ 2 := by
  have hs : (0.49 : ℝ) ^ 2 ≤ (A - η) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num) (by linarith)
  have ht : (1 / 2 : ℝ) ^ 2 ≤ A ^ 2 := by gcongr
  have hr := mul_le_mul_of_nonneg_left hA he
  constructor <;> nlinarith

/-- Compare two toroidal fluxes at fixed complete-vessel flux. This
bound includes the current-free case where every circle has the same
longitudinal period as the reference and hence zero excess mean. -/
theorem marked_flux_lower {F H common fringe commonArea fringeArea
    circleCeiling edgeCeiling : ℝ}
    (ledger : F + common + fringe = H)
    (circles : common ≤ circleCeiling * commonArea)
    (edges : fringe ≤ edgeCeiling * fringeArea) :
    H - circleCeiling * commonArea - edgeCeiling * fringeArea ≤ F := by linarith

/-- The transverse virial with a 5.05 T peak directly bounds how much
normalized toroidal flux can remain inside the outer magnetic mark. -/
theorem nominal_marked_flux_upper {F μ δ pressure cap : ℝ} (hδ : δ ≤ 0.001)
    (hμ : 0.00000125 ≤ μ) (hp : 0.77 * 320000 ≤ pressure) (hc : 0 ≤ cap)
    (peak : cap ≤ (5.05 : ℝ) ^ 2)
    (virial : F ^ 2 + μ * (2 - δ) * pressure ≤ (1 + δ) * cap) : F < 4.992 := by
  have bend : 1.999 ≤ 2 - δ := by linarith
  have base : 0 ≤ μ * (2 - δ) := mul_nonneg (by linarith) (by linarith)
  have low : (0.00000125 : ℝ) * 1.999 * (0.77 * 320000) ≤
      μ * (2 - δ) * pressure := by gcongr
  have up : (1 + δ) * cap ≤ 1.001 * (5.05 : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 1.001) hc).trans
      (mul_le_mul_of_nonneg_left peak (by norm_num))
  by_contra! bad
  have hsq : (4.992 : ℝ) ^ 2 ≤ F ^ 2 := by gcongr
  linarith only [hsq, low, up, virial]

/-- The actual measured-drive exclusion combines the finite flux budget
with the transverse stress inequality, without a separate inner cut-flux
assumption. Common-circle excess is zero in the source-free fixed-drive gap. -/
theorem source_free_excludes {F H fringe μ δ pressure cap : ℝ} (hδ : δ ≤ 0.001)
    (hμ : 0.00000125 ≤ μ) (hp : 0.77 * 320000 ≤ pressure) (hc : 0 ≤ cap)
    (peak : cap ≤ (5.05 : ℝ) ^ 2) (reference : 4.9995 ≤ H)
    (fringeBound : fringe ≤ 0.06 / 120) (wholeFlux : F + fringe = H)
    (virial : F ^ 2 + μ * (2 - δ) * pressure ≤ (1 + δ) * cap) : False := by
  have h := nominal_marked_flux_upper hδ hμ hp hc peak virial
  linarith only [h, reference, fringeBound, wholeFlux]

/-- At fixed whole-vessel flux the cutoff and pressure require some
full circle with an excess field above 0.002 T. Areas are in units
of the effective area V/(2π Rmin) of the outer magnetic mark. -/
theorem required_circle {Y : Type*} [MeasurableSpace Y] (area : Measure Y)
    [IsFiniteMeasure area] (circle : Y → ℝ) {F H fringe : ℝ}
    (integrable : Integrable circle area)
    (areaBound : area.real univ ≤ 25 / 8) (reference : 4.9995 ≤ H)
    (marked : F < 4.992) (edge : fringe ≤ 0.06 / 120)
    (ledger : F + (∫ y, circle y ∂area) + fringe = H) :
    ∃ y, 0.002 < circle y := by
  by_contra! below
  have comp := integral_mono_ae integrable (integrable_const (0.002 : ℝ))
    (Filter.Eventually.of_forall below)
  rw [integral_const, smul_eq_mul] at comp
  linarith only [comp, ledger, marked, edge, reference, areaBound]

/-- Ampère circulation at a complete laboratory circle relative to
the fixed wall period. This is the oriented current crossing a ribbon
with full-longitude boundary loops, in amperes. -/
theorem nominal_ribbon_current {R μ I mean : ℝ} (hR : 4000000000 ≤ R)
    (hμ : μ ≤ 0.00000126) (hμpos : 0 < μ) (excess : 0.002 < mean)
    (ampere : μ * I = 2 * Real.pi * R * mean) : 39000000000000 < I := by
  have hπ := Real.pi_gt_d2
  have prod : 2 * (3.14 : ℝ) * 4000000000 * 0.002 ≤ 2 * Real.pi * R * mean := by
    gcongr
  by_contra! small
  have up := (mul_le_mul_of_nonneg_left small hμpos.le).trans
    (mul_le_mul_of_nonneg_right hμ (by norm_num))
  linarith only [ampere, prod, up]

end PlasmaLean.Equilibrium.SectionFlux
