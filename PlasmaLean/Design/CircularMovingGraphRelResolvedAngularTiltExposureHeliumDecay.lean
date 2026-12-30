/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumEnvelope

/-! # Uniform decay of the normalized high-energy part -/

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

theorem vanish_envelope :
    Tendsto (fun n : ℕ => envelope 2000 n) atTop (𝓝 0) := by
  have l : Tendsto (fun n : ℕ => (freq 2000 - freq 1950)*(n:ℝ)) atTop atBot :=
    tendsto_const_nhds.neg_mul_atTop (sub_neg.mpr gap) tendsto_natCast_atTop_atTop
  simpa only [envelope,Function.comp_def,mul_zero] using
    (Real.tendsto_exp_atBot.comp l).const_mul (square 7000)

theorem decay (q L : ℝ) (X : PhaseHilbert) :
    Tendsto (fun n : ℕ => read q L (pick (restPart n)) X) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (show Tendsto (fun n : ℕ => ‖current q L‖ * (envelope 2000 n * ‖X‖)) atTop (𝓝 0) by
      simpa only [zero_mul,mul_zero] using (vanish_envelope.mul_const ‖X‖).const_mul ‖current q L‖)
  intro n
  let b := rest_mask (Nat.cast_nonneg (α:=ℝ) n)
  rw [← b.read]
  exact ((current q L).le_opNorm _).trans (mul_le_mul_of_nonneg_left (b.bound X) (norm_nonneg _))

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
