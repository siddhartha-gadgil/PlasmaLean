/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandTails

/-! # A spectrometer recording energies from 500 to 1300 keV -/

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

/-- Measured energy equals the true energy plus s times a standard
normal deviate. Accept readings between 500 and 1300 keV. -/
def gaussian (s e : ℝ) : ℝ :=
  ∫ x in ((500-e)/s)..((1300-e)/s), normal x

theorem gaussian_continuous (s : ℝ) : Continuous (gaussian s) := by
  let f := fun a => ∫ x in (0:ℝ)..a, normal x
  have c : Continuous f :=
    intervalIntegral.continuous_primitive (fun _ _ => normal_int.intervalIntegrable) 0
  have h : gaussian s = fun e => f ((1300-e)/s) - f ((500-e)/s) := by
    ext e
    unfold gaussian f
    rw [intervalIntegral.integral_interval_sub_left
      normal_int.intervalIntegrable normal_int.intervalIntegrable]
  rw [h]
  exact (c.comp (show Continuous (fun e : ℝ => (1300-e)/s) by fun_prop)).sub
    (c.comp (show Continuous (fun e : ℝ => (500-e)/s) by fun_prop))

variable {s : ℝ}

theorem gaussian_value (p : 0 < s) (e : ℝ) :
    gaussian s e = ∫ x in Ioc ((500-e)/s) ((1300-e)/s), normal x :=
  intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) p.le)

theorem gaussian_range (p : 0 < s) (e : ℝ) : gaussian s e ∈ Icc 0 1 := by
  rw [gaussian_value p]
  refine ⟨integral_nonneg normal_nonneg,?_⟩
  exact (setIntegral_le_integral normal_int (ae_of_all _ normal_nonneg)).trans_eq
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)

theorem gaussian_pass (p : 0 < s) (m : s ≤ 100) :
    Throughput 700 1100 0.9 (gaussian s) := by
  refine ⟨(gaussian_continuous _).measurable,gaussian_range p,by norm_num,?_⟩
  intro e h
  rw [gaussian_value p]
  refine center_mass.le.trans (setIntegral_mono_set normal_int.integrableOn
    (ae_of_all _ normal_nonneg) (ae_of_all _ ?_))
  intro x j
  refine ⟨lt_of_le_of_lt ?_ j.1,le_trans j.2 ?_⟩
  · rw [div_le_iff₀ p]
    linarith only [h.1,m]
  rw [le_div_iff₀ p]
  linarith only [h.2,m]

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
