/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.WallVirial
public import PlasmaLean.Theory.Kinetic.WallFluxPressure
import Mathlib.Tactic

/-! # Transverse virial on a toroidal control volume

The displacement points away from a circular centerline in the meridional
plane. Its derivative has eigenvalues 1, 1 and (R − R₀)/R in the local
orthonormal frame. The estimates use the weak stress test on the full
toroidal control volume and its actual outward traction. -/

public section
noncomputable section

namespace PlasmaLean.Equilibrium.ToroidalTransverseVirial

open MeasureTheory

/-- Twice μ times excess MHD stress contracted with the gradient of
the transverse displacement. A is the squared toroidal field component. -/
def density (μ ψ P S A : ℝ) : ℝ := 2 * μ * (2 + ψ) * P + 2 * A + ψ * (S - 2 * A)

/-- Use the orthonormal component order radial, vertical, toroidal. -/
theorem stress_contraction (μ ψ P : ℝ) (B : Vec3) :
    2 * (WallVirial.stress μ P B 0 0 + WallVirial.stress μ P B 1 1 +
      ψ * WallVirial.stress μ P B 2 2) =
      density μ ψ P (WallVirial.squareStrength B) (B 2 ^ 2) := by
  rw [WallVirial.horizontal_contraction]
  simp [WallVirial.stress, WallVirial.squareStrength, density]
  ring

/-- The bending error only costs the squared field cap. The excess
pressure is allowed to be arbitrarily large and nonnegative. -/
theorem density_floor {μ δ ψ P S A cap : ℝ} (hμ : 0 ≤ μ) (hψ : |ψ| ≤ δ)
    (hp : 0 ≤ P) (ha : 0 ≤ A) (hs : A ≤ S) (hc : S ≤ cap) :
    2 * μ * (2 - δ) * P + 2 * A - δ * cap ≤ density μ ψ P S A := by
  have hmag : |S - 2 * A| ≤ cap := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod := mul_le_mul hψ hmag (abs_nonneg _) ((abs_nonneg _).trans hψ)
  rw [← abs_mul] at hprod
  have hpress := mul_nonneg (mul_nonneg hμ hp) (show 0 ≤ ψ + δ by
    linarith [(abs_le.mp hψ).1])
  unfold density
  nlinarith only [hpress, (abs_le.mp hprod).1]

/-- Bound the actual surface integral. Area is normalized by the same
volume as the bulk integral; weight is X·n on the outer magnetic surface. -/
theorem boundary_work_upper {Y : Type*} [MeasurableSpace Y] (area : Measure Y)
    (s weight : Y → ℝ) {cap δ : ℝ} (hc : 0 ≤ cap)
    (hs : ∀ᵐ y ∂area, s y ≤ cap) (hw : ∀ᵐ y ∂area, 0 ≤ weight y)
    (iw : Integrable weight area) (isw : Integrable (fun y => s y * weight y) area)
    (geometry : (∫ y, weight y ∂area) ≤ 2 + δ) :
    (∫ y, s y * weight y ∂area) ≤ (2 + δ) * cap := by
  have h := integral_mono_ae isw (iw.const_mul cap) (by
    filter_upwards [hs, hw] with y hy hwy
    exact mul_le_mul_of_nonneg_right hy hwy)
  rw [integral_const_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left geometry hc]

/-- The prescribed outer toroidal cut flux is the mean of q Bφ
when scaled by 2π Rmin/volume, where q = Rmin/R belongs to [0,1]. -/
theorem flux_mean_square {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (q v : X → ℝ) (hq : ∀ᵐ x ∂ν, |q x| ≤ 1)
    (iv : Integrable (fun x => q x * v x) ν) (iv₂ : Integrable (fun x => v x ^ 2) ν) :
    (∫ x, q x * v x ∂ν) ^ 2 ≤ ∫ x, v x ^ 2 ∂ν := by
  have h := WallFluxPressure.weighted_moment_sq_le ν (w := fun _ => 1)
    (v := fun x => q x * v x) (e := fun x => v x ^ 2) (by simp)
    (by
      filter_upwards [hq] with x hx
      rw [mul_pow]
      have hsq : q x ^ 2 ≤ 1 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp hx).2)
          (show 0 ≤ 1 + q x by linarith [(abs_le.mp hx).1])]
      nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (v x))])
    (integrable_const 1) (by simpa using iv) (by simpa using iv₂)
  simpa using h

/-- Exact contraction integrated against normalized volume, followed by
the physical boundary traction estimate. Free internal sheets contribute
no term when normal total stress is continuous. -/
theorem volume_pressure_bound {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (ψ P S A : X → ℝ) {μ δ cap wall : ℝ}
    (hμ : 0 ≤ μ) (hψ : ∀ᵐ x ∂ν, |ψ x| ≤ δ) (hp : ∀ᵐ x ∂ν, 0 ≤ P x)
    (hfield : ∀ᵐ x ∂ν, 0 ≤ A x ∧ A x ≤ S x ∧ S x ≤ cap)
    (ip : Integrable P ν) (ia : Integrable A ν)
    (iw : Integrable (fun x => density μ (ψ x) (P x) (S x) (A x)) ν)
    (weak : (∫ x, density μ (ψ x) (P x) (S x) (A x) ∂ν) = wall)
    (traction : wall ≤ (2 + δ) * cap) :
    (∫ x, A x ∂ν) + μ * (2 - δ) * (∫ x, P x ∂ν) ≤ (1 + δ) * cap := by
  have ipart : Integrable (fun x => 2 * μ * (2 - δ) * P x + 2 * A x) ν :=
    (ip.const_mul _).add (ia.const_mul _)
  have low : Integrable (fun x => 2 * μ * (2 - δ) * P x + 2 * A x - δ * cap) ν :=
    ipart.sub (integrable_const _)
  have h := integral_mono_ae low iw (by
    filter_upwards [hψ, hp, hfield] with x hx hxP hxB
    exact density_floor hμ hx hxP hxB.1 hxB.2.1 hxB.2.2)
  rw [integral_sub ipart (integrable_const _), integral_add (ip.const_mul _) (ia.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, weak] at h
  simp [Measure.real] at h
  linarith only [h, traction]

/-- A 4.999 T normalized cut flux, thin bending and a mean pressure of
220 kPa exclude 5.05 T. The nominal marked solid and the higher-pressure
whole-vessel test both exceed this mean under their respective inputs. -/
theorem nominal_peak {δ μ cap fluxSq pressure : ℝ} (hδ : δ ≤ 1 / 1000)
    (hμ : 1.25 / 1000000 ≤ μ) (hF : (4.999 : ℝ) ^ 2 ≤ fluxSq)
    (hp : 220000 ≤ pressure) (hc : 0 ≤ cap)
    (bound : fluxSq + μ * (2 - δ) * pressure ≤ (1 + δ) * cap) :
    (5.05 : ℝ) ^ 2 < cap := by
  by_contra! h
  have hmid : 1.999 ≤ 2 - δ := by linarith
  have hbase : 0 ≤ μ * (2 - δ) := mul_nonneg (by linarith) (by linarith)
  have low : (1.25 / 1000000 : ℝ) * 1.999 * 220000 ≤
      μ * (2 - δ) * pressure := by gcongr
  have up : (1 + δ) * cap ≤ 1.001 * (5.05 : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 1.001) hc).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))
  linarith only [low, up, hF, bound]

/-- The jump law alone suffices at a single free magnetic sheet, with
an interior guide at least 4.9999 T and excess pressure at least 320 kPa. -/
theorem free_sheet_peak {μ drop insideSq outsideSq : ℝ} (hμ : 1.25 / 1000000 ≤ μ)
    (hp : 320000 ≤ drop) (hi : (4.9999 : ℝ) ^ 2 ≤ insideSq)
    (jump : outsideSq = insideSq + 2 * μ * drop) : (5.079 : ℝ) ^ 2 < outsideSq := by
  have h : (1.25 / 1000000 : ℝ) * 320000 ≤ μ * drop := by gcongr
  linarith only [h, hi, jump]

/-- If the exterior flux surplus at the upper trial field exceeds the
total annular deficit, a strictly subceiling compensation matches the
initial whole-vessel flux. The trial family supplies continuous flux. -/
theorem cylinder_flux_compensation (flux : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hsize : b ≤ 17 / 32) (continuousFlux : ContinuousOn flux (Set.Icc 5 5.05))
    (deficit : flux 5 < 5)
    (upper : 5 + 0.05 * (1 - b ^ 2) - 0.018 ≤ flux 5.05) :
    ∃ c ∈ Set.Ioo (5 : ℝ) 5.05, flux c = 5 := by
  have hsq : b ^ 2 ≤ (17 / 32 : ℝ) ^ 2 := by gcongr
  have hi : 5 < flux 5.05 := by linarith only [upper, hsq]
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc (by norm_num : (5 : ℝ) ≤ 5.05)
    continuousFlux ⟨deficit.le, hi.le⟩
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, he⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

end PlasmaLean.Equilibrium.ToroidalTransverseVirial
