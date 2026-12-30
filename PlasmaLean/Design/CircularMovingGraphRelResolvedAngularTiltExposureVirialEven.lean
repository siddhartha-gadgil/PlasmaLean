/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialStatic

/-! # Parity cancels the momentum rotation even with the inverse rate weight -/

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

theorem resting_even (d : BalancedPulse b W S w Λ L F hi rate) (z p : Space) :
    resting d (z,1,-p) = resting d (z,1,p) := by
  simp [resting,piece_sign,Angular.parity]

theorem even_slice (a : TestProfile H) (z : Space)
    (even : ∀ p, H (z,1,-p) = H (z,1,p)) (p u : Space) :
    Angular.derivative H (z,1,-p) (0,-u) = Angular.derivative H (z,1,p) (0,u) := by
  have c : HasFDerivAt (fun x : Space => -x) (-ContinuousLinearMap.id ℝ Space) p :=
    (hasFDerivAt_id p).neg
  have k := (Velocity.slice_diff a z 1 (-p)).comp p c
  have e : Velocity.slice H z 1 ∘ (fun x : Space => -x) = Velocity.slice H z 1 := funext even
  rw [e] at k
  have m := k.unique (Velocity.slice_diff a z 1 p)
  exact DFunLike.congr_fun m u

theorem turned_flip (a : TestProfile H) (q : ℝ) (z B E p : Space)
    (even : ∀ p, H (z,1,-p) = H (z,1,p)) :
    turned H q z B E (1,-p) = -turned H q z B E (1,p) := by
  have j : Average.V (masses 1) (-p) = -Average.V (masses 1) p := by
    simp [Average.V,Collision.H]
  have k : kick q B (1,-p) = -kick q B (1,p) := by
    change charges q 1 • (Velocity.spin B (Average.V (masses 1) (-p))) =
      -(charges q 1 • (Velocity.spin B (Average.V (masses 1) p)))
    rw [j,map_neg,smul_neg]
  have l : mobility q E (1,-p) = -mobility q E (1,p) := by
    simp [mobility,j]
  rw [turned,turned,k,l,even_slice a z even,neg_mul]

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
