/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionPairs

/-! # Slowing, pressure feedback and radiation under the physical clock -/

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

namespace ReactionLaw

variable {k : ℝ} (b : Calibrated) (P : Parameters) (u : Cell)

/-- The selection window acts on unscaled alpha momentum. -/
def slow (f : Phase) := ∫ x, Window.alphaGate x * f (4,x)

/-- Transfer frequency in inverse seconds. -/
def transfer (k : ℝ) := 3/k

def moment (f : Phase) (h : Space → ℝ) :=
  ∫ x, Window.alphaGate x * f (4,x) * h x

def deposit (k : ℝ) (f : Phase) :=
  transfer k * moment f (shellK Collision.A) - 22.5 * (transfer k * slow f)

def pressure (k : ℝ) (b : Calibrated) (P : Parameters) (f : Phase) :=
  score P lostU f - score P bornU f + transfer k * moment f (Kernel.pressureTest Collision.A) -
    b.ash.pressure * (transfer k * slow f)

def emission (f : Phase) :=
  let n := number f
  (5.35/160.2176634)*10*n 2*(n 0+n 1+4*(n 3+n 4))*Real.sqrt (2*mean f/3)

/-- The transition in power density narrows with the same factor as
the power density itself. The excess is measured per physical second. -/
def capture (k : ℝ) (p r : ℝ) :=
  (p-r) * smoothTransition (k^2*(p-r))

def removed (k : ℝ) (b : Calibrated) (P : Parameters) (f : Phase) :=
  emission f + capture k
    (deposit k f - (b.high.energy-b.low.energy)/18 * pressure k b P f) (emission f)

theorem slow_eq :
    slow (population k u) = k⁻¹ * rawFast u := by
  rw [slow,rawFast,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [population]
  ring

theorem moment_eq (h : Space → ℝ) :
    moment (population k u) h =
      k⁻¹ * ∫ x, Window.alphaGate x * u (4,x) * h x := by
  rw [moment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [population]
  ring

theorem deposit_eq :
    deposit k (population k u) = k⁻¹^2 * rawDeposit u := by
  rw [deposit,rawDeposit,moment_eq,slow_eq,transfer]
  ring

theorem pressure_eq :
    pressure k b P (population k u) = k⁻¹^2 * rawPressure b P u := by
  rw [pressure,rawPressure,pair,pair,moment_eq,slow_eq,transfer]
  ring

theorem emission_eq (p : 0 < k) :
    emission (population k u) = k⁻¹^2 * rawRadiation u := by
  simp only [emission,rawRadiation,mean_eq u p,count_eq]
  ring

theorem capture_eq (q : 0 < k) (p r : ℝ) :
    capture k (k⁻¹^2 * p) (k⁻¹^2 * r) = k⁻¹^2 * cooling p r := by
  rw [capture,cooling,← mul_sub,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero 2 q.ne'),mul_assoc]

theorem removed_eq (p : 0 < k) :
    removed k b P (population k u) = k⁻¹^2 * rawRemoved b P u := by
  rw [removed,rawRemoved,emission_eq u p,deposit_eq,pressure_eq,
    mul_left_comm ((b.high.energy-b.low.energy)/18),← mul_sub,capture_eq p,mul_add]

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
