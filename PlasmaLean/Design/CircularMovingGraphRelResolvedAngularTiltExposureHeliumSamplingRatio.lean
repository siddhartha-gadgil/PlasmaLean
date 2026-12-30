/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSamplingData

/-! # Pairwise comparisons eliminate the fitted energy scale -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

theorem fit_pair (d : BalancedPulse b W S w Λ L F hi rate)
    {N : ℕ} {y η : ℝ} (p : 0 < y) (r : η ∈ Ioo (0:ℝ) 1)
    (h : ¬ MissSample (electricJoules d) N y η) {m k : ℕ} (a : m ≤ N) (u : k ≤ N) :
    (1-η)*‖normalizedElectric d (sampleTime m/y)‖^2 ≤
      (1+η)*‖normalizedElectric d (sampleTime k/y)‖^2 := by
  let B := pressureUnit * SI.light^3 / 8
  have q : 0 < B := by
    have l := light_pos
    have v : 0 < pressureUnit := by norm_num [pressureUnit,Fusion.keV]
    unfold B
    positivity
  unfold MissSample at h
  push Not at h
  obtain ⟨H,g⟩ := h
  have bound (j : ℕ) (e : j ≤ N) :
      B*‖normalizedElectric d (sampleTime j/y)‖^2 ∈ Icc ((1-η)*H) ((1+η)*H) := by
    have z := g j e
    have t := pow_pos (div_pos (sampleTime_pos j) p) 4
    have w : electricJoules d (sampleTime j/y) =
        B*‖normalizedElectric d (sampleTime j/y)‖^2 * (sampleTime j/y)^4 :=
      (div_eq_iff t.ne').mp (electric_exact d _)
    dsimp only at z
    rw [w] at z
    obtain ⟨z₁,z₂⟩ := abs_le.mp (le_of_not_gt z)
    constructor
    · apply le_of_mul_le_mul_right _ t
      linarith only [z₁]
    · apply le_of_mul_le_mul_right _ t
      linarith only [z₂]
  apply le_of_mul_le_mul_left _ q
  linarith only [mul_le_mul_of_nonneg_left (bound m a).2 (sub_nonneg.mpr r.2.le),
    mul_le_mul_of_nonneg_left (bound k u).1 (add_nonneg zero_le_one r.1.le)]

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
