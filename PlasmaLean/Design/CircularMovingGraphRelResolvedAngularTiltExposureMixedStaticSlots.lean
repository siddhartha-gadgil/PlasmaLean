/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedStaticClock

/-! # Subtracting the tritium-only orbit slot by slot -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Mixed

variable {R y : ℝ} {Q : ℝ → ℝ}

theorem Band.split (h : Band R Q y α) (i : Fin 6) (g : ℝ → ℝ) (t : ℝ) :
    g (α i*t) - g (primary y i*t) = g (others α i*t) - g 0 := by
  by_cases p : i = 1
  · simp [primary,others,p,h.tritium]
  simp [primary,others,p]

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem Band.remove (h : Band R Q y α) (t : ℝ) :
    moving d₀ α t - Exposure.moving d₀ y t =
    moving d₀ (others α) t - launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) := by
  let U := angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun _ r => 1/r^3)
  funext z
  have a := h.split z.2.1 (fun s => U s z) t
  dsimp only [U] at a
  rw [Angular.angular_zero] at a
  rw [Pi.sub_apply,Pi.sub_apply]
  unfold moving clock Exposure.moving Exposure.clock
  rw [angular_rescale x _ _ α,angular_rescale x _ _ (others α),angular_rescale x _ _ (primary y)]
  exact a

theorem Band.remove_transport (h : Band R Q y α) (t : ℝ) :
    transport d₀ (moving d₀ α t) - transport d₀ (Exposure.moving d₀ y t) =
      transport d₀ (moving d₀ (others α) t) -
      transport d₀ (launch x (chargeUnit ε) (J.state w Λ (S (w/Λ)))) := by
  let U := angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (fun _ r => 1/r^3)
  funext z
  have a := h.split z.2.1 (fun s => transport d₀ (U s) z) t
  dsimp only [U] at a
  rw [Angular.angular_zero] at a
  rw [Pi.sub_apply,Pi.sub_apply]
  unfold transport moving clock Exposure.moving Exposure.clock
  rw [advect_rescale x _ _ α,advect_rescale x _ _ (others α),advect_rescale x _ _ (primary y)]
  exact a

end Mixed

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
