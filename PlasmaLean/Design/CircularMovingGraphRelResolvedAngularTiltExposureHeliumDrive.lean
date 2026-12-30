/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumLaunch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCellOrigin

/-! # Only fusion populates the fast helium slot at launch -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

theorem transport_zero (d : BalancedPulse b W S w Λ L F hi rate) (z p : Space) :
    transport d (orbit d 0) (z,4,p) = 0 := by
  have r : Angular.slot (orbit d 0) 4 = 0 := by
    rw [orbit_zero]
    rfl
  rw [transport,advect,Angular.derivative]
  change (fderiv ℝ (Angular.slot (orbit d 0) 4) (z,p)) _ = _
  rw [r]
  simp

theorem source_zero (d : BalancedPulse b W S w Λ L F hi rate) :
    ∀ᵐ z, ∀ᵐ p, source d 0 (z,4,p) = reaction₀ d (z,4,p) := by
  have g : data (orbit d 0) = d.profile.data.total := by
    apply Lp.ext
    exact (datum_ae (orbit_mem d 1 le_rfl)).trans
      (by rw [orbit_zero]; exact EventuallyEq.symm d.profile.data.law)
  filter_upwards [Measure.ae_ae_of_ae_prod (source_ae d (show (0:ℝ) ≤ 0 from le_rfl))]
    with z h
  filter_upwards [species_ae h 4] with p m
  rw [m,drive,Pi.sub_apply,g]
  change reaction₀ d (z,4,p) - transport d (orbit d 0) (z,4,p) = _
  rw [transport_zero,sub_zero]

theorem raw_zero {P : Parameters} {a : Calibrated} {U : Cell}
    (h : Fuels P U) (l : ∀ᵐ p : Space, U (4,p) = 0) :
    ∀ᵐ p : Space, rawLaw a P U (4,p) = rawGate a U * Reaction.density P Local.alpha U p := by
  filter_upwards [l,h.birth heliumChart channels.1] with p m b
  simp [rawLaw,Reaction.physical,Reaction.place,m,b]

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
