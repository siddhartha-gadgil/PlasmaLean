/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailSplit

/-! # The constant term left by a relaxing source and a damped kernel -/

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

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {slow : P →L[ℝ] H} {fast : ℝ → P →L[ℝ] H} {G : ℝ → P} {X : P}
  {a A B : ℝ}
  {f : ℝ → H} {C : ℝ}

def bias (slow : P →L[ℝ] H) (fast : ℝ → P →L[ℝ] H) (G : ℝ → P) (X : P) : H :=
  (∫ t in Ioi 0, slow (G t - X)) + ∫ t in Ioi 0, fast t X

def transient (slow : P →L[ℝ] H) (fast : ℝ → P →L[ℝ] H) (G : ℝ → P) (X : P) (s : ℝ) :=
  correction slow fast G s - (s • slow X + bias slow fast G X)

variable (h : Damped fast G X a A B)
include h

theorem Damped.transient_bound (slow : P →L[ℝ] H) [CompleteSpace H] (u : 0 ≤ s) :
    ‖transient slow fast G X s‖ ≤
      (‖slow‖*B/a + A*‖X‖/a + s*(A*B))*Real.exp (-a*s) := by
  have e : transient slow fast G X s =
      ((∫ t in Ioc 0 s, slow (G t - X)) - (∫ t in Ioi 0, slow (G t - X))) +
      ((∫ t in Ioc 0 s, fast t X) - (∫ t in Ioi 0, fast t X)) +
      (∫ t in Ioc 0 s, fast (s-t) (G t-X)) := by
    rw [transient,h.split slow u,bias]
    abel
  rw [e,add_mul,add_mul]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((h.slow_tail slow).remainder u) (h.fast_tail.remainder u))) (h.cross_bound u))

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
