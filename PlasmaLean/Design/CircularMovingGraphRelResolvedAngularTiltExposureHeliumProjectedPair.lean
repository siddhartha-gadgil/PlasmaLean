/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedFlat
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticExtract

/-! # Directional fits require compatible ratios at every sample -/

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

namespace Sampling

theorem pair (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d)
    (D : Set Space) (e : Space) (m₁ : MeasurableSet D) (m₂ : D ⊆ expand Λ v.W)
    {N : ℕ} {y η : ℝ} (p : 2 ≤ y) (v : η ∈ Ioo (0:ℝ) 1)
    (h : ¬ MissSample (Sensor.measuredJoules d D e r) N y η) {m k : ℕ}
    (a : m ≤ N) (u : k ≤ N) :
    (1-η)*‖Sensor.probe D e (normalizedElectric d (sampleTime m/y))‖^2 ≤
      (1+η)*‖Sensor.probe D e (normalizedElectric d (sampleTime k/y))‖^2 := by
  let B := pressureUnit * SI.light^3 / 8
  have q : 0 < B := by
    have l := light_pos
    have j : 0 < pressureUnit := by norm_num [pressureUnit,Fusion.keV]
    unfold B
    positivity
  have j : 0 < y := by linarith only [p]
  unfold MissSample at h
  push Not at h
  obtain ⟨H,g⟩ := h
  have bound (i : ℕ) (b : i ≤ N) :
      B*‖Sensor.probe D e (normalizedElectric d (sampleTime i/y))‖^2 ∈
        Icc ((1-η)*H) ((1+η)*H) := by
    have z := g i b
    have t := pow_pos (div_pos (sampleTime_pos i) j) 4
    have ht : sampleTime i/y ∈ Icc (0:ℝ) 10 :=
      ⟨(div_pos (sampleTime_pos i) j).le,((div_le_one j).mpr
        ((sampleTime_mem i).2.trans p)).trans (by norm_num)⟩

    have w : Sensor.joules d D e (sampleTime i/y) =
        B*‖Sensor.probe D e (normalizedElectric d (sampleTime i/y))‖^2 * (sampleTime i/y)^4 :=
      (div_eq_iff t.ne').mp (directional_exact d D e _)
    dsimp only at z
    rw [Sensor.measured_eq d D e r m₁ m₂ ht,w] at z
    obtain ⟨z₁,z₂⟩ := abs_le.mp (le_of_not_gt z)
    constructor
    · apply le_of_mul_le_mul_right _ t
      linarith only [z₁]
    · apply le_of_mul_le_mul_right _ t
      linarith only [z₂]
  apply le_of_mul_le_mul_left _ q
  linarith only [mul_le_mul_of_nonneg_left (bound m a).2 (sub_nonneg.mpr v.2.le),
    mul_le_mul_of_nonneg_left (bound k u).1 (add_nonneg zero_le_one v.1.le)]

end Sampling

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
