/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseSpan

/-! # Reachable tests from spatial coefficients and arbitrary time envelopes -/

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

namespace PolynomialPackets


variable {G : Species.Phase → ℝ}

theorem scaled (h : Radial (fun _ => G)) (a : Coeff) {g : ℝ → ℝ}
    (c : ContDiff ℝ ∞ g) :
    Radial (fun s z => G z * (g s * a.val z.2.1 z.1)) := by
  refine ⟨h.toProfile.mul (Y:=fun s z => g s * a.val z.2.1 z.1) ?_,?_⟩
  · intro i
    change ContDiff ℝ ∞ (fun z : ℝ × Space × Space => g z.1 * a.val i z.2.1)
    exact (c.comp contDiff_fst).mul ((a.smooth i).comp (contDiff_fst.comp contDiff_snd))
  intro t x i p p' e
  exact congrArg (· * (g t * a.val i x)) (h.constant t x i p p' e)

theorem flexible_power (h : Radial (fun _ => G)) (a : Coeff) (b : Space) (n : ℕ) :
    Flexible (fun _ z => G z * (a.val z.2.1 z.1 * ⟪z.2.2,b⟫^n)) := by
  intro g c
  convert (scaled h a c).packet_reachable b n using 1
  funext t z
  unfold packet
  ring

theorem flex_sum {X Y : Species.Phase → ℝ}
    (h : Flexible (fun _ => X)) (j : Flexible (fun _ => Y)) :
    Flexible (fun _ => X+Y) := by
  intro g c
  convert (h g c).add (j g c) using 1
  funext t z
  simp [mul_add]

theorem flex_smul {X : Species.Phase → ℝ} (h : Flexible (fun _ => X)) (r : ℝ) :
    Flexible (fun _ => r • X) := by
  intro g c
  convert h (fun t => g t * r) (c.mul contDiff_const) using 1
  funext t z
  simp [mul_assoc]

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
