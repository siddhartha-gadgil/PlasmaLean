/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumGate

/-! # A sufficient density range in the transition to the outer plasma -/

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

open Velocity LaunchStress

theorem active (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d)
    (thin : M*(w/Λ) ≤ 1/20) :
    ∀ᵐ a, 1/2 ≤ gasFraction v w Λ a →
      (J.state w Λ (S (w/Λ))).pressure a ∈ Icc (28:ℝ) 30 →
      (J.state w Λ (S (w/Λ))).current a ≠ 0 → Live d r a := by
  let Z := J.state w Λ (S (w/Λ))
  filter_upwards [d.origin_at_zero r.traces] with a t g o l
  have h : Z.scale a = 1 := cold_high g
  have n : Z.pressure a = J.pressure (w/Λ) (Λ⁻¹ • a) := pressure_scale J d.length a
  have j : |thirdTrace (Z.stress a)| ≤ M*(w/Λ)*Z.pressure a := by
    rw [n]
    exact trace_bound (d.stress.bound _)
  have p : Z.pressure a ∈ Icc (28:ℝ) 30 := o
  have f := j.trans (mul_le_mul_of_nonneg_right thin ((show (0:ℝ) ≤ 28 by norm_num).trans p.1))
  have i : (calibrated x).number 1 (Z.pressure a) (Z.stress a) ∈ Icc (0.8:ℝ) 1 := by
    rw [Mixture.number,Moments.count,calibrated_total]
    constructor <;> linarith [(abs_le.mp f).1,(abs_le.mp f).2,p.1,p.2]
  refine ⟨?_,l,?_,?_⟩
  · change Z.scale a ∈ _
    rw [h]
    norm_num
  · change 0 < (calibrated x).number (Z.scale a) (Z.pressure a) (Z.stress a)
    rw [h]
    exact lt_of_lt_of_le (by norm_num) i.1
  rw [← t,warm_gate d a h i]
  exact one_pos

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
