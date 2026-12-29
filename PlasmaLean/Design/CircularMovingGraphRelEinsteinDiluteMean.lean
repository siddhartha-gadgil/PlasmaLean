/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDilutePlane

/-! # True Lebesgue means across physical intervals -/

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

variable {t : ℝ}

theorem physical_plane_int (ha : 0 < a) (pl : 0 < Λ) (ht : t ∈ Icc 0 (a^2*10)) :
    Integrable (physicalPlane r t) ∧ Integrable (displacementPlane r t) := by
  have n := inv_ne_zero (pow_pos ha 2).ne'
  have ht' := dilute_time ha ht
  constructor
  · rw [show physicalPlane r t = _ from funext (physical_plane_eq r ha t)]
    exact ((amperes_integrable r (effective_pos ha) pl ht').comp_smul n).const_mul _
  rw [show displacementPlane r t = _ from funext (displacement_plane_eq r ha t)]
  exact ((coulombs_int r d.wall pl ht').comp_smul n).const_mul _

private theorem average_scale (F : ℝ → ℝ) {q : ℝ} (p : 0 < q) (l u k : ℝ) :
    (∫ η in Ioo (q*l) (q*u), k * F (q⁻¹*η)) / (q*u-q*l) =
      k * ((∫ η in Ioo l u, F η) / (u-l)) := by
  have im : q⁻¹ • Ioo (q*l) (q*u) = Ioo l u := by
    change (fun x => q⁻¹*x) '' Ioo (q*l) (q*u) = _
    rw [image_mul_left_Ioo (inv_pos.mpr p),inv_mul_cancel_left₀ p.ne',inv_mul_cancel_left₀ p.ne']
  rw [integral_const_mul]
  have e := Measure.setIntegral_comp_smul_of_pos volume F (Ioo (q*l) (q*u)) (inv_pos.mpr p)
  simp only [Module.finrank_self,pow_one,inv_inv,im,smul_eq_mul] at e
  rw [e,← mul_sub,← mul_assoc,mul_comm k q,mul_assoc,mul_div_mul_left _ _ p.ne',
    mul_div_assoc]

theorem physical_mean_eq (ha : 0 < a) (l u t : ℝ) :
    physicalMean r (a^2*l) (a^2*u) t =
      a^2 * ((∫ η in Ioo l u, amperes r (t/a^2) η) / (u-l)) := by
  unfold physicalMean
  simp_rw [physical_plane_eq r ha]
  exact average_scale _ (pow_pos ha _) _ _ _

theorem displacement_average_eq (ha : 0 < a) (l u t : ℝ) :
    displacementAverage r (a^2*l) (a^2*u) t =
      a^4 * ((∫ η in Ioo l u, coulombs r (t/a^2) η) / (u-l)) := by
  unfold displacementAverage
  simp_rw [displacement_plane_eq r ha]
  exact average_scale _ (pow_pos ha _) _ _ _

theorem physical_endpoint {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3)
      d.W C Λ) (ha : 0 < a) (l u t : ℝ) :
    physicalMean r (size a Λ*l) (size a Λ*u) t =
      a^2 * Relaxation.Aperture.mean r l u (t/a^2) := by
  rw [size,mul_assoc (a^2),mul_assoc (a^2),physical_mean_eq r ha,Relaxation.Aperture.mean,mul_sub]

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
