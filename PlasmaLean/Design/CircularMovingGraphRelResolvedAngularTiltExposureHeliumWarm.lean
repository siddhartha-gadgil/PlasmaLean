/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumEnergy
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCellOrigin

/-! # Particle counts and energy in the warm part of the launch -/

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

theorem origin_warm (d : BalancedPulse b W S w Λ L F hi rate) (a : Space)
    (h : (J.state w Λ (S (w/Λ))).scale a = 1) :
    let Z := J.state w Λ (S (w/Λ))
    let N := (calibrated x).number 1 (Z.pressure a) (Z.stress a)
    let G := d.origin a
    rawCount G 0 = N/2 ∧ rawCount G 1 = N/2 ∧ rawCount G 2 = N ∧
      rawCount G 3 = 0 ∧ rawCount G 4 = 0 ∧
      (∫ p : Space, G (2,p) * energy p) = N*x.control.k 0 := by
  intro Z N G
  let Y := (calibrated x).profile (chargeUnit ε) 1 (Z.pressure a) (Z.current a) (Z.stress a)
  have f (i : Fin 6) : ∀ᵐ p : Space, G (i,p) = Y.val (i,p) := by
    filter_upwards [species_ae (d.origin_ae a) i] with p e
    rw [show G (i,p) = launch x _ Z (a,i,p) from e,launch,show Z.scale a = 1 from h]
  have k (i : Fin 6) : rawCount G i = ∫ p : Space, Y.val (i,p) :=
    integral_congr_ae (f i)
  rw [k,k,k,k,k]
  let M := (calibrated x).moments 1
  obtain ⟨m,n,o⟩ := (calibrated x).counts zero_lt_one N
    (M.deuteron (chargeUnit ε) 1 (Z.current a)) (M.electron (chargeUnit ε) 1 (Z.current a))
      (M.adjust weights 1) (axes (Z.stress a))
  refine ⟨m,n,o,integral_zero _ _,integral_zero _ _,?_⟩
  trans ∫ p : Space, Y.val (2,p) * energy p
  · apply integral_congr_ae
    filter_upwards [f 2] with p w
    rw [w]
  exact electron_energy x N (M.electron (chargeUnit ε) 1 (Z.current a))
    (M.adjust weights 1) (axes (Z.stress a))

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
