/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticBandSignal

/-! # Readout errors after calibration and background subtraction -/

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


/-- Error model with a relative helium count error, then an independent
additive residual, and a relative error in neutron production. The
duration k scales physical time. -/
structure Instrument (k S N Y R : ℝ) : Prop where
  source : Relative 0.1 S R
  readout : ∃ Y₀, Relative 0.07 N Y₀ ∧ |Y-Y₀| ≤ 0.003*k*S

variable {k S N Y R : ℝ} (a : Instrument k S N Y R)

include a

theorem Instrument.positive (h : 0 < S) : 0 < R :=
  lt_of_lt_of_le (mul_pos (by norm_num) h) a.source.bounds.1

theorem Instrument.small (p : 0 < k) (h : 0 < S) (n : N ≤ 0.0005*k*S) :
    Y/R < 0.004*k := by
  apply (div_lt_iff₀ (a.positive h)).mpr
  obtain ⟨e,r,l⟩ := a.readout
  linarith only [n,r.bounds.2,(abs_le.mp l).2,mul_pos p h,
    mul_le_mul_of_nonneg_left a.source.bounds.1 p.le]

theorem Instrument.large (p : 0 < k) (h : 0 < S) (n : 0.0117*k*S ≤ N) :
    0.007*k < Y/R := by
  apply (lt_div_iff₀ (a.positive h)).mpr
  obtain ⟨e,r,l⟩ := a.readout
  linarith only [n,r.bounds.1,(abs_le.mp l).1,mul_pos p h,
    mul_le_mul_of_nonneg_left a.source.bounds.2 p.le]

end BandPass

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
