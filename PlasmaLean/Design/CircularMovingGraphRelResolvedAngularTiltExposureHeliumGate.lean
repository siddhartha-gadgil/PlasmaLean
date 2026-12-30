/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumWarm

/-! # Full activation in the warm part despite the nonradial launch -/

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

theorem warm_gate (d : BalancedPulse b W S w Λ L F hi rate) (a : Space)
    (h : (J.state w Λ (S (w/Λ))).scale a = 1)
    (g : let Z := J.state w Λ (S (w/Λ))
         (calibrated x).number 1 (Z.pressure a) (Z.stress a) ∈ Icc (0.8:ℝ) 1) :
    rawGate v.a.p (d.origin a) = 1 := by
  let Z := J.state w Λ (S (w/Λ))
  let N := (calibrated x).number 1 (Z.pressure a) (Z.stress a)
  obtain ⟨p,q,l,s₁,s₂,e⟩ := origin_warm d a h
  have u : N ∈ Icc (0.8:ℝ) 1 := g
  have i : rawMean (d.origin a) = x.control.k 0 := by
    rw [rawMean,l]
    exact (congrArg (· / N) e).trans (mul_div_cancel_left₀ _ (by linarith [u.1] : N ≠ 0))
  obtain ⟨y,z⟩ := x.control.plateau (show (0:ℝ) ∈ Icc 0 10 by norm_num)
  change 3.74 < x.control.k 0 - v.a.p.low.energy at y
  change 0.9 < v.a.p.high.energy - x.control.k 0 at z
  unfold rawGate
  dsimp only
  rw [p,q,l,s₁,s₂,i]
  suffices ∀ x y v w : ℝ, 1 ≤ x → 1 ≤ y → 1 ≤ v → 1 ≤ w →
      Real.smoothTransition x * Real.smoothTransition y * Real.smoothTransition v *
        Real.smoothTransition w = 1 by
    apply this <;> dsimp [N,Z] at u <;> linarith [u.1,u.2]
  intro x y v w i j k l
  simp [Real.smoothTransition.one_of_one_le i,Real.smoothTransition.one_of_one_le j,
    Real.smoothTransition.one_of_one_le k,Real.smoothTransition.one_of_one_le l]

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
