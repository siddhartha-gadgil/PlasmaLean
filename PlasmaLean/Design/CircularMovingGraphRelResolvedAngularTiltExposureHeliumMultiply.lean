/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPick

/-! # Successive primitives of the fast helium kernel -/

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

theorem square_pos (e : ℝ) : 0 < square e := pow_pos (time_pos _) _

theorem square_cont : Continuous square := time_cont.pow 2

theorem square_band (e : ℝ) : square 1 ≤ square e ∧ square e ≤ square 7000 :=
  ⟨pow_le_pow_left₀ (time_pos 1).le (inv_anti₀ (freq_pos _) (freq_band e).2) 2,
   pow_le_pow_left₀ (time_pos e).le (time_le _) 2⟩

theorem square_mask : Mask (pick square) (square 7000) :=
  pick_mask square_cont.measurable fun e => (abs_of_pos (square_pos _)).trans_le (square_band e).2

theorem unit_mask : Mask (pick 1) 1 :=
  pick_mask measurable_const fun _ => abs_one.le

theorem square_mul (y : Species.Momentum) : pick square y * dipole y = pick time y := by
  unfold pick square time dipole
  split
  · rw [sq,mul_assoc,inv_mul_cancel₀ (freq_pos _).ne',mul_one]
  rw [zero_mul]

theorem time_mul (y : Species.Momentum) : pick time y * dipole y = pick 1 y := by
  unfold pick time dipole
  split
  · exact inv_mul_cancel₀ (freq_pos _).ne'
  rw [zero_mul]

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
