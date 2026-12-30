/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailSource

/-! # Exponential approach to the forcing of the scalar tritium endpoint -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem source_decay :
    ∃ K ≥ (0:ℝ), ∀ s ≥ (0:ℝ),
      ‖source d s - finalSource d‖ ≤ K * Real.exp (-gap L*s) := by
  obtain ⟨k,p,u⟩ := packed_cost d
  refine ⟨k * ‖pack (orbit d 0)-pack (resting d)‖ +
    ‖streamOrbit d 0 - streamEnd d‖,by positivity,?_⟩
  intro s hs
  have h : Real.exp (-gap L*(3*s)) ≤ Real.exp (-gap L*s) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith)
      (neg_nonpos.mpr (gap_pos L).le))
  have g (X : PhaseHilbert) : ‖attenuation L (3*s) X‖ ≤ Real.exp (-gap L*s) * ‖X‖ :=
    (attenuation_bound L X (by positivity)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [source_eq d hs,finalSource_eq,sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ?_
  have l := u (orbit_input d hs) (resting_input d)
  rw [phase_eq d hs] at l
  rw [stream_eq d hs,add_mul,mul_right_comm k,mul_comm ‖streamOrbit d 0 - streamEnd d‖,
    mul_assoc]
  exact add_le_add (l.trans (mul_le_mul_of_nonneg_left (g _) p)) (g _)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
