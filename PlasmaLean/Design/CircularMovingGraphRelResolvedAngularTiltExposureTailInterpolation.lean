/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailSupport
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSemigroup

/-! # Angular attenuation of the orbit and of the streaming term -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem interpolate {f g p : Species.Phase → ℝ}
    (a : MemLp f 2 Species.ν) (b : MemLp g 2 Species.ν) (c : MemLp p 2 Species.ν)
    (u : 0 ≤ s) (l : ∀ z, p z = f z + Real.exp (-(6/‖z.2.2‖^3)*s) * (g z - f z))
    (v : ∀ z : Species.Phase, ¬(z.2.1 = 1 ∧ 0 < ‖z.2.2‖ ∧ ‖z.2.2‖ ≤ L) → g z = f z) :
    pack p - pack f = attenuation L (3*s) (pack g - pack f) := by
  apply Lp.ext
  rw [pack_sub c a,pack_sub b a]
  refine (pack_ae (c.sub a)).trans (EventuallyEq.trans ?_
    (attenuation_ae L _ (by positivity)).symm)
  filter_upwards [pack_ae (b.sub a)] with z j
  rw [j,Pi.sub_apply,Pi.sub_apply,l,add_sub_cancel_left,rateMask]
  split
  · rw [show -(6/‖z.2.2‖^3)*s = -(2/‖z.2.2‖^3)*(3*s) by ring]
  next h => rw [v z h,sub_self,mul_zero,mul_zero]

def streamOrbit (s : ℝ) := pack (transport d (orbit d s))
def streamEnd := pack (transport d (resting d))

theorem stream_eq (u : 0 ≤ s) :
    streamOrbit d s - streamEnd d =
      attenuation L (3*s) (streamOrbit d 0 - streamEnd d) :=
  interpolate (transport_mem d (resting_input d)) (transport_mem d (orbit_input d le_rfl))
    (transport_mem d (orbit_input d u)) u (transport_eq d u)
    (fun z h => (tritium_only d z h).2)

theorem phase_eq (u : 0 ≤ s) :
    pack (orbit d s) - pack (resting d) =
      attenuation L (3*s) (pack (orbit d 0) - pack (resting d)) :=
  interpolate (resting_mem d 2) (orbit_mem d 2 le_rfl) (orbit_mem d 2 u) u
    (orbit_eq d s) (fun z h => (tritium_only d z h).1)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
