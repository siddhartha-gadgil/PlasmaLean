/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumMultiply

/-! # Separate the slowly damped tail from the signed energy window -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure

namespace Helium

open Rel.Transfer Rel.Kernel.Local.Reaction

/-- The rate at 1950 keV normalizes the backwards continuation. -/
def spectrum (t e : ℝ) := square e * Real.exp ((freq e - freq 1950)*t)

def signedPart (t : ℝ) := (Iio (2000:ℝ)).indicator (spectrum t)
def restPart (t : ℝ) := (Ici (2000:ℝ)).indicator (spectrum t)

theorem spectrum_pos (t e : ℝ) : 0 < spectrum t e := mul_pos (square_pos _) (Real.exp_pos _)

theorem spectrum_meas (t : ℝ) : Measurable (spectrum t) :=
  (square_cont.mul (((freq_cont.sub continuous_const).mul continuous_const).rexp)).measurable

theorem signed_meas (t : ℝ) : Measurable (signedPart t) :=
  (spectrum_meas t).indicator measurableSet_Iio

theorem signed_zero (t e : ℝ) (p : 2000 ≤ e) : signedPart t e = 0 :=
  indicator_of_notMem (notMem_Iio.mpr p) _

theorem signed_ge (p : 0 ≤ t) (e : ℝ) : square 1 * lowBand e ≤ signedPart t e := by
  unfold lowBand signedPart
  by_cases a : e < 1950
  · rw [indicator_of_mem (mem_Iio.mpr a),mul_one,
      indicator_of_mem (mem_Iio.mpr (a.trans (by norm_num)))]
    exact (square_band e).1.trans (le_mul_of_one_le_right (square_pos _).le
      (Real.one_le_exp_iff.mpr (mul_nonneg (sub_nonneg.mpr (freq_anti a.le)) p)))
  rw [indicator_of_notMem (notMem_Iio.mpr (not_lt.mp a)),mul_zero]
  exact indicator_nonneg (fun _ _ => (spectrum_pos _ _).le) _

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
