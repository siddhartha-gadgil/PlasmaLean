/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandHard

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # A Gaussian response bound for finite energy channels -/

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

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace BandPass

open ProbabilityTheory

def normal : ℝ → ℝ := gaussianPDFReal 0 1

theorem normal_apply (x : ℝ) :
    normal x = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2) := by
  simp [normal,gaussianPDFReal]

theorem normal_cont : Continuous normal := by
  rw [show normal = fun x => _ from funext normal_apply]
  fun_prop

theorem normal_deriv (x : ℝ) :
    HasDerivAt (fun z => -normal z) (x * normal x) x := by
  simp_rw [normal_apply]
  have j := (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2*Real.pi))⁻¹).neg
  convert! j using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

theorem normal_int : Integrable normal := integrable_gaussianPDFReal 0 1

theorem normal_nonneg (x : ℝ) : 0 ≤ normal x := gaussianPDFReal_nonneg 0 1 x

theorem normal_symm (x : ℝ) : normal (-x) = normal x := by
  rw [normal_apply,normal_apply,neg_sq]

theorem positive_tail {a b : ℝ} (p : 0 < a) (h : a ≤ b) :
    (∫ x in a..b, normal x) ≤ normal a / a := by
  have d := (continuous_id.mul normal_cont).intervalIntegrable (μ:=volume) a b
  rw [le_div_iff₀ p,mul_comm,← intervalIntegral.integral_const_mul]
  have m : (∫ x in a..b, a * normal x) ≤ ∫ x in a..b, x * normal x :=
    intervalIntegral.integral_mono_on h ((continuous_const.mul normal_cont).intervalIntegrable _ _)
      d (fun x hx => mul_le_mul_of_nonneg_right hx.1 (normal_nonneg _))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun z => -normal z)
    (fun x _ => normal_deriv x) d] at m
  linarith only [m,normal_nonneg b]

theorem right_tail {a : ℝ} (p : 0 < a) :
    (∫ x in Ioi a, normal x) ≤ normal a / a := by
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a normal_int.integrableOn tendsto_id)
  filter_upwards [eventually_ge_atTop a] with t h
  exact positive_tail p h

theorem left_tail {a : ℝ} (p : 0 < a) :
    (∫ x in Iic (-a), normal x) ≤ normal a / a := by
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Iic (-a) normal_int.integrableOn tendsto_id)
  filter_upwards [eventually_le_atBot (-a)] with t h
  have i := intervalIntegral.integral_comp_neg (a:=a) (b:=-t) normal
  simp only [normal_symm,neg_neg] at i
  rw [id_eq,← i]
  exact positive_tail p (by linarith)

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
