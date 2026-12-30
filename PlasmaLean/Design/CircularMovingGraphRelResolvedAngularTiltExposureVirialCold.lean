/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialSensors

/-! # A common zero-reaction rim for all tritium exposure times -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

def Off (_d : BalancedPulse b W S w Λ L F hi rate) (δ : ℝ) : Prop :=
  ∀ H, UniformSeed _d H → ∀ᵐ z, gasFraction v w Λ z ≤ δ →
    ∀ᵐ u ∂Species.μ, collision (_d.evolution.run 0).source 0 (data H) (z,u) = 0

theorem cold_all (b : Family J x (chargeUnit ε) M 10) :
    ∃ δ > (0:ℝ), ∀ {W : Set Space} {w Λ L F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {S : ℝ → Ray.MatrixField} {rate : Fin 6 → ℝ → ℝ}
      (d : BalancedPulse b W S w Λ L F hi rate), Off d δ := by
  obtain ⟨δ,p,u⟩ := low_electrons b
  refine ⟨δ,p,?_⟩
  intro W w Λ L F hi S rate d H a
  let y := Sensors.radial _ b.box F hi
  filter_upwards [u d,collision_law (d.evolution.run 0).source a.sensors 0,
    a.electrons] with z m l q hz
  have j : (y.v.electrons (atPoint (data H) z)-0.6)*(0.15)⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (q.trans_le (m hz))) (by positivity)
  filter_upwards [l] with p e
  rw [e,Sensors.law,Rel.Transfer.Window.physicalGate,
    Real.smoothTransition.zero_of_nonpos j,mul_zero,zero_mul,zero_mul,zero_mul]

theorem Off.mono (h : Off d δ) (p : t ≤ δ) : Off d t :=
  fun H a => (h H a).mono fun _ u k => u (k.trans p)

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
