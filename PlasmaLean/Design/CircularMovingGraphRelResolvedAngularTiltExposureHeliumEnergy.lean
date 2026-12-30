/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgePatch

/-! # The electron energy per particle survives the angular modulation -/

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

def energy := shellK (restEnergy Bosch.electron)

theorem energy_mean (x : Zone v.a c 1) :
    (∫ p, energy p ∂(calibrated x).E.law) = x.control.k 0 := by
  have h : (0:ℝ) ∈ Icc (0:ℝ) 10 := by norm_num
  change (∫ p, energy p ∂(ENNReal.ofReal (1:ℝ) • x.electronFlow 0)) = _
  rw [ENNReal.ofReal_one,one_smul,x.electronFlow_eq h]
  have eq := (Species.Packet.electron (x.control.profile h)).eval (shellK _)
    (kinetic_meas (restEnergy Bosch.electron))
  rw [Zone.electrons]
  exact eq.symm.trans (x.control.values h).2.1

theorem electron_energy (x : Zone v.a c 1) (N : ℝ) (a : Space)
    (f : Slots → ℝ) (g : Slots → Space) :
    (∫ p, Layer.density (calibrated x).E.packet 1 1 N a f g p * energy p) =
      N*x.control.k 0 := by
  have r := (calibrated x).E.radial
  have h : Layer.Radial (calibrated x).E.law energy :=
    ⟨r.spherical,r.bounded,by unfold energy shellK; fun_prop,
      fun l p => by simp [energy,shellK]⟩
  let := (calibrated x).E.prob
  rw [Layer.density_test _ _ _ _ _ _ zero_lt_one h.continuous.measurable,
    one_mul,← energy_mean x,← h.shape_mean f g N a]
  apply integral_congr_ae
  filter_upwards with p
  rw [one_smul,mul_comm]

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
