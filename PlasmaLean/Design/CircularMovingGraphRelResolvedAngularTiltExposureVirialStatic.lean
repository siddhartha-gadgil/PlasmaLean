/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialSlow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureInverse

/-! # The weighted tritium current and its momentum cutoff -/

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

def delayWeight (p : Space) := ‖p‖^3/2

theorem delay_cont : Continuous delayWeight := by unfold delayWeight; fun_prop

theorem static_read (X : PhaseHilbert) (E : Space) (q L : ℝ) :
    ∀ᵐ z, Sensor.direction E (static q L X z) =
      charges q 1 * ∫ p : Space, (inverseMask L (1,p) * X (z,1,p)) *
        ⟪Average.V (masses 1) p,E⟫ := by
  let K := fun z : Species.Phase => inverseMask L z.2 * X z
  have u : Tritium.screen 1 K = K := by
    funext z
    by_cases j : z.2.1 = 1 <;> simp [Tritium.screen,K,j,inverseMask]
  have a : ∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → K z = 0 := by
    filter_upwards with z b
    have e : ¬ ‖z.2.2‖ ≤ L := fun n => b ⟨trivial,mem_closedBall_zero_iff.mpr n⟩
    simp [K,inverseMask,e]
  have l := Tritium.screen_current q 1 E ((inverse_mask L).mem X) a
  change ∀ᵐ z, Sensor.direction E (toCurrent q L (Tritium.screen 1 K) z) = _ at l
  rw [u] at l
  exact l

theorem exterior (d : BalancedPulse b W S w Λ L F hi rate) (z : Space) (p : Space)
    (n : L < ‖p‖) :
    advect (chargeUnit ε) 0 (magnetic v w Λ) (resting d) (z,1,p) = 0 := by
  have e : Angular.slot (resting d) 1 =ᶠ[𝓝 (z,p)] 0 := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (continuous_norm.continuousAt.eventually (lt_mem_nhds n))] with y a
    exact not_ne_iff.mp fun b =>
      (show L < ‖y.2‖ from a).not_ge ((resting_support d (y.1,1,y.2) b).2.trans
        (strict_radius d).le)
  change fderiv ℝ (Angular.slot (resting d) 1) (z,p) _ = 0
  rw [e.fderiv_eq,fderiv_zero]
  rfl

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
