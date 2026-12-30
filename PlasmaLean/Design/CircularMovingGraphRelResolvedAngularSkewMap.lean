/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewFloor

/-! # The intercept and the two angular probes as a finite-rank family -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)


open Onset.Skew

variable {σ : ℝ}



abbrev Readout (D : Set Space) := Lp ℝ 2 (volume.restrict D)

def stationary : Space →L[ℝ] Readout D :=
  (probeFamily D).flip (intercept d)

def pair : Space →L[ℝ] Readout D × Readout D :=
  ((probeFamily D).flip (scatter d.profile.data 0)).prod
    ((probeFamily D).flip (scatter d.profile.data 2))

theorem affine_probe (s t : ℝ) :
    stationary d D e + (s • (pair d D e).1 + t • (pair d D e).2) =
      probe D e (affine d s t) := by
  rw [affine,map_add,map_add,map_smul,map_smul,add_comm]
  rfl

theorem pair_ae :
    let Y := J.state w Λ (S (w/Λ))
    ∀ᵐ z ∂volume.restrict D, ∃ a > (0:ℝ), ∃ b > (0:ℝ),
      (pair d D e).1 z = -(a*⟪e,Y.current z⟫) ∧
      (pair d D e).2 z = -(b*⟪e,Y.current z⟫) := by
  intro Y
  obtain ⟨u,v⟩ := opposed d
  filter_upwards [probe_ae D e (scatter d.profile.data 0),probe_ae D e (scatter d.profile.data 2),
    ae_restrict_of_ae (s:=D) (current_value d),ae_restrict_of_ae (s:=D) u,
    ae_restrict_of_ae (s:=D) v] with z h k p i j
  obtain ⟨a,r,i⟩ := i
  obtain ⟨b,s,j⟩ := j
  rw [i,p,map_neg,map_smul,read_source,inner_neg_right,real_inner_smul_right] at h
  rw [j,p,map_neg,map_smul,read_source,inner_neg_right,real_inner_smul_right] at k
  exact ⟨a,r,b,s,h,k⟩

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
