/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMean

/-! # Conduction and displacement on physical half-planes -/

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
open LaunchSI

open Conduction
open scoped Interval Pointwise

variable {tol : ℝ} {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
variable (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s rate d.W C Λ tol)

namespace ScanSI

variable {t w H l u : ℝ}

theorem clock (ha : 0 < a) (f : ℝ → ℝ)
    (i : IntervalIntegrable f volume (t/a^2) (w/a^2)) :
    IntervalIntegrable (fun s => a^2 * f (s/a^2)) volume t w ∧
      (∫ s in t..w, a^2 * f (s/a^2)) = a^4 * (∫ s in t/a^2..w/a^2, f s) := by
  have n := (pow_pos ha 2).ne'
  constructor
  · have j := i.comp_mul_left (c := (a^2)⁻¹) (by finiteness) (by finiteness)
    simp only [div_inv_eq_mul,div_mul_cancel₀ _ n,← div_eq_inv_mul] at j
    exact j.const_mul _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_div _ n,smul_eq_mul]
  ring

theorem plane_balance (ha : 0 < a) (q : Conduction.Ready d.v d.W H Λ)
    (ht : t ∈ Icc 0 (a^2*10)) (hw : w ∈ Icc 0 (a^2*10)) (le : t ≤ w) :
    ∀ᵐ η ∂volume.restrict (Ioo (-(size a Λ*H)) (size a Λ*H)),
      IntervalIntegrable (fun s => physicalPlane r s η) volume t w ∧
      (∫ s in t..w, physicalPlane r s η) =
        displacementPlane r t η - displacementPlane r w η := by
  have k := section_balance r d.wall (effective_pos ha) q
    (dilute_time ha ht) (dilute_time ha hw) (div_le_div_of_nonneg_right le (sq_nonneg _))
  rw [Conduction.band,ae_restrict_iff' measurableSet_Ioo] at k
  rw [ae_restrict_iff' measurableSet_Ioo]
  have p := pow_pos ha 2
  have m := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero p.ne')
  filter_upwards [m.ae k] with η h hη
  have b : (a^2)⁻¹ • η ∈ Ioo (-(SI.light*Λ*H)) (SI.light*Λ*H) := by
    rw [smul_eq_mul,← div_eq_inv_mul,mem_Ioo,lt_div_iff₀ p,div_lt_iff₀ p,
      neg_mul,mul_comm _ (a^2),← mul_assoc,← size]
    constructor
    · exact hη.1
    simpa only [size,mul_assoc,mul_comm,mul_left_comm] using hη.2
  obtain ⟨i,e⟩ := h b
  rw [smul_eq_mul] at i e
  obtain ⟨j,g⟩ := clock ha _ i
  simp_rw [physical_plane_eq r ha,displacement_plane_eq r ha]
  exact ⟨j,by rw [g,e,mul_sub]⟩

private theorem average (q : Conduction.Ready d.v d.W H Λ) (he : 0 < Gyro.epsVac/a^2)
    (b : Ioo l u ⊆ Conduction.band H (SI.light*Λ))
    (ht : t ∈ Icc (0:ℝ) 10) (hw : w ∈ Icc 0 10) (le : t ≤ w) :
    let f := fun s => (∫ η in Ioo l u, amperes r s η) / (u-l)
    IntervalIntegrable f volume t w ∧
      (∫ s in t..w, f s) = (∫ η in Ioo l u, coulombs r t η)/(u-l) -
        (∫ η in Ioo l u, coulombs r w η)/(u-l) := by
  intro f
  have i : Integrable (Function.uncurry (amperes r))
      ((volume.restrict (Ioc t w)).prod (volume.restrict (Ioo l u))) :=
    (amperes_space_time r he q.1 ht hw).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le]
    exact i.integral_prod_left.div_const _
  unfold f
  rw [intervalIntegral.integral_of_le le,integral_div,integral_integral_swap i,
    ← sub_div,← integral_sub (coulombs_int r d.wall q.1 ht).restrict
      (coulombs_int r d.wall q.1 hw).restrict]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset b
    (section_balance r d.wall he q ht hw le)] with η e
  rw [← intervalIntegral.integral_of_le le,e.2]

/-- A time balance for every offset detector inside the geometry
window. The window may be chosen after fixing both observation times. -/
theorem mean_balance (ha : 0 < a) (q : Conduction.Ready d.v d.W H Λ)
    (hl : -(size a Λ*H) ≤ l) (hu : u ≤ size a Λ*H)
    (ht : t ∈ Icc 0 (a^2*10)) (hw : w ∈ Icc 0 (a^2*10)) (le : t ≤ w) :
    IntervalIntegrable (physicalMean r l u) volume t w ∧
      (∫ s in t..w, physicalMean r l u s) =
        displacementAverage r l u t - displacementAverage r l u w := by
  have p := pow_pos ha 2
  have b : Ioo (l/a^2) (u/a^2) ⊆ Conduction.band H (SI.light*Λ) := by
    apply Ioo_subset_Ioo
    · rw [le_div_iff₀ p,neg_mul,mul_comm _ (a^2),← mul_assoc,← size]
      exact hl
    rw [div_le_iff₀ p,mul_comm _ (a^2),← mul_assoc,← size]
    exact hu
  obtain ⟨i,e⟩ := average r q (effective_pos ha) b
    (dilute_time ha ht) (dilute_time ha hw) (div_le_div_of_nonneg_right le p.le)
  obtain ⟨j,g⟩ := clock ha _ i
  have g₁ := funext (physical_mean_eq r ha (l/a^2) (u/a^2))
  have g₂ := funext (displacement_average_eq r ha (l/a^2) (u/a^2))
  rw [mul_div_cancel₀ _ p.ne',mul_div_cancel₀ _ p.ne'] at g₁ g₂
  rw [g₁,g₂]
  exact ⟨j,by rw [g,e,mul_sub]⟩

end ScanSI

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
