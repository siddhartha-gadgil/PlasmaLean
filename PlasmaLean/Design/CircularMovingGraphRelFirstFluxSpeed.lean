/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxMoments

/-! # Speed bounds under the common sharp launch calibration -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

variable {μ : Measure Space} {m U C : ℝ}

/-- An electron carrying the measured pressure must cover at least
this mean distance per unit nominal flight. -/
theorem electron_lower (w : MomentumLaw μ m U) (p : 510 < m) (q : m < 512)
    (j : 25.5 ≤ U) (h : ∀ᵐ x ∂μ, shellK m x ≤ 34) : 0.268 < number μ m := by
  have a : 0 < m := by linarith only [p]
  have g : 2 * pressureMoment μ m ≤ 190 * number μ m := by
    unfold pressureMoment number
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae ((pressure_int w a h).const_mul _) (w.integrable.norm.const_mul _)
    filter_upwards [h] with x k
    rw [pressure_speed a]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 190)).mp
    rw [shell_id (m:=m)]
    exact (mul_le_mul k (by linarith only [k,q] : 2*m + shellK m x ≤ 1058)
      (by linarith only [a,shellK_nonneg m x]) (by norm_num)).trans (by norm_num)
  rw [w.moment] at g
  linarith only [g,j]

/-- Averaging the tangent inequality v ≤ 100 v² + 0.0025 is enough
for either of the half-abundant fuel populations. -/
theorem fuel_upper (w : MomentumLaw μ m U) (p : 1875000 < m)
    (d : μ.real univ = 1/2) (j : U ≤ 22.5/2)
    (h : ∀ᵐ x ∂μ, shellK m x ≤ 200) : number μ m < 0.005/2 := by
  let : IsFiniteMeasure μ := w.finite
  have a : 0 < m := by linarith only [p]
  have g : number μ m ≤ (200/1875000) * pressureMoment μ m + μ.real univ * 0.0025 := by
    unfold pressureMoment number
    rw [← smul_eq_mul (μ.real univ),← integral_const,← integral_const_mul]
    have f := (pressure_int w a h).const_mul (200/1875000)
    rw [← integral_add f (integrable_const _)]
    apply integral_mono_ae w.integrable.norm (f.add (integrable_const _))
    filter_upwards [h] with x k
    have l := (velocity_bounds a le_rfl
      (show shellK m x ∈ Icc 0 200 from ⟨shellK_nonneg _ _,k⟩)).2.1
    rw [← speed_sq] at l
    change speed m x ≤ 200/1875000 * pressureAt m (shellK m x) + 0.0025
    linarith only [sq_nonneg (speed m x - 0.005),l,
      mul_le_mul_of_nonneg_right p.le (sq_nonneg (speed m x))]
  rw [w.moment,d] at g
  linarith only [g,j]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
