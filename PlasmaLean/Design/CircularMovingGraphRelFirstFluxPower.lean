/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCeiling

/-! # Strict positivity and upper bounds on kinetic energy in flight -/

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

theorem power_nn (μ : Measure Space) (m : ℝ) : 0 ≤ power μ m :=
  integral_nonneg fun x => mul_nonneg (shellK_nonneg _ x) (norm_nonneg _)

theorem power_pos (w : MomentumLaw μ m U) (p : 0 < m) (a : 0 < U)
    (h : ∀ᵐ x ∂μ, shellK m x ≤ C) : 0 < power μ m := by
  have n : ∀ᵐ x ∂μ, 0 ≤ pressureAt m (shellK m x) := by
    filter_upwards with x
    have z := shellK_nonneg m x
    unfold pressureAt
    positivity
  have g := (integral_pos_iff_support_of_nonneg_ae n (pressure_int w p h)).mp
    (w.moment.trans_gt a)
  apply (integral_pos_iff_support_of_nonneg_ae _ (power_int w p h)).mpr
  · apply g.trans_le
    apply measure_mono
    intro x hx
    change pressureAt m (shellK m x) ≠ 0 at hx
    refine mul_ne_zero (fun u => hx (by rw [u]; simp [pressureAt])) fun f => hx ?_
    have j := pressure_speed p x
    rw [f,mul_zero] at j
    linarith only [j]
  exact ae_of_all _ fun x => mul_nonneg (shellK_nonneg _ x) (norm_nonneg _)

theorem electron_power (w : MomentumLaw μ m U) (p : 510 < m)
    (s : U ∈ Ico 25.5 25.51) (h : ∀ᵐ x ∂μ, shellK m x ≤ 34) :
    0 < power μ m ∧ power μ m ≤ 0.35 * 26.816 := by
  have a : 0 < m := by linarith
  refine ⟨power_pos w a (by linarith only [s.1]) h,?_⟩
  have k : (∫ x, shellK m x ∂μ) ≤ 1.034 * U := by
    rw [← w.moment,pressureMoment,← integral_const_mul]
    exact integral_mono_ae (energy_int w h) ((pressure_int w a h).const_mul _)
      (h.mono fun _ r => shell_pressure_bound p.le r)
  have g := power_upper w a h (h.mono fun _ r => speed_cap (by norm_num) p.le r
    (by norm_num : (0:ℝ) ≤ 0.35) (by norm_num))
  linarith only [s.2,k,g]

theorem ion_power (w : MomentumLaw μ m U) (p : 1875000 < m)
    (s : (∫ x, shellK m x ∂μ) ≤ 22.5/2)
    (h : ∀ᵐ x ∂μ, shellK m x ≤ 200) :
    power μ m ≤ 0.015 * (22.5/2) := by
  have a : 0 < m := by linarith
  have g := power_upper w a h (h.mono fun _ r => speed_cap (by norm_num) p.le r
    (by norm_num : (0:ℝ) ≤ 0.015) (by norm_num))
  linarith only [g,s]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
