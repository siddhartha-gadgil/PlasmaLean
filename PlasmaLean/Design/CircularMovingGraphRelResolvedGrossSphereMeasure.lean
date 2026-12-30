/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossSphereArea

/-! # Exact sphere area and the coefficient in the inverse-radius formula -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open MaxwellGroup.Kirchhoff Real
namespace IsotropicFlux

variable {t : ℝ} {φ : Space → ℝ}

theorem surface_area : Gross.area Gross.spherePoint = 4*π := by
  have d : Gross.area Gross.spherePoint =
      ∫ q in Gross.angles, (1:ℝ) * (sin (q.2/2)/2) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with q h
    rw [one_mul]
    exact jac_sphere h
  have p : 0 ≤ 2*π := by positivity
  rw [d,Gross.angles,Measure.volume_eq_prod,← Measure.prod_restrict,
    integral_prod_mul (fun _ => (1:ℝ)) (fun θ => sin (θ/2)/2),
    setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc,sub_zero,max_eq_left p,
    integral_div,← intervalIntegral.integral_of_le p,intervalIntegral.integral_comp_div sin
      (by norm_num : (2:ℝ) ≠ 0),zero_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    integral_sin,cos_zero,cos_pi,smul_eq_mul]
  ring

theorem sphere_area (u : Space) (r : ℝ) :
    Gross.area (Gross.sphereChart u r) = 4 * π * r^2 := by
  rw [Gross.sphereChart,Gross.area_resize,surface_area,mul_comm]

theorem sharp_round_bound (r : ℝ) : Gross.roundBound r = 3/r := by
  rw [Gross.roundBound,surface_area]
  by_cases h : r = 0
  · simp [h]
  field_simp

theorem count_coefficient (x : Zone v.a c 1) (i : PulseSpecies) :
    Gross.countCost x Gross.spherePoint (ball 0 1) i =
      3 * pulse x (position i) (fun _ => 1) I / (2 * (10^20*launchShare i)) := by
  rw [Gross.countCost,area x _ continuous_const (fun _ _ => rfl) Gross.sphere_smooth
    measurableSet_Icc Subset.rfl,surface_area,Gross.initial,Gross.ball_volume _ zero_le_one]
  have p : 0 < 10^20 * launchShare i := by cases i <;> norm_num [launchShare]
  field_simp

theorem heat_coefficient (x : Zone v.a c 1) :
    Gross.energyCost x Gross.spherePoint (ball 0 1) =
      3 * (∑ i, pulse x i (SI.kinetic i) I) / (2 * (10^20*launchShare .electron)) := by
  rw [Gross.energyCost,Gross.energy]
  have a (i) := area x i (SI.smooth i).continuous (kinetic i)
    Gross.sphere_smooth measurableSet_Icc Subset.rfl
  simp_rw [a]
  rw [← Finset.sum_div,← Finset.mul_sum,surface_area,Gross.initial,Gross.ball_volume _ zero_le_one]
  have p : 0 < 10^20 * launchShare .electron := by norm_num [launchShare]
  field_simp

end IsotropicFlux

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
