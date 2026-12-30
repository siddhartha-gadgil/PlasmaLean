/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSample

/-! # Backward products from the selected beams lie strictly below 1950 keV -/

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

private theorem backward_incident (a : i.Accepted) (k : i.E ∈ Icc (11:ℝ) 15)
    (l : i.I ≤ 325) (m : ⟪i.P,(o : Space)⟫ = -54000) : i.alphaK o < 1950 := by
  rw [i.alpha_formula a (mem_sphere_zero_iff_norm.mp o.property),m]
  have j := i.W_pos
  have t : 162000 ≤ Collision.kstar i.W := by
    apply Real.le_sqrt_of_sq_le
    have h := (i.center_window a).1
    have n := Collision.masses.2.2.2.1.1
    have g : 3560 + Collision.A ≤ Collision.h i.W := by linarith only [h]
    linarith only [pow_le_pow_left₀ (by linarith only [n]) g 2,n]
  have g : i.W ≤ 4684617 := by
    linarith only [Collision.masses.2.2.1.2,(i.W_active a).2]
  have d : 0.03457 ≤ Collision.kstar i.W / i.W :=
    (le_div_iff₀ j).mpr (by linarith only [t,g])
  have b : (Collision.h i.W/i.W)*(i.I-i.E) ≤ 0.7965*314 :=
    mul_le_mul (i.alpha_share a).2.le (by linarith only [l,k.1]) i.center.2.2.1 (by norm_num)
  unfold Incident.alphaMean
  linarith only [d,b,(i.alpha_affine a).2,k.2]

theorem sample_low (h : ‖p‖ = 27000) (m : ⟪p,(o : Space)⟫ = -27000) :
    kinetic (Local.alpha (p,p) o) < 1950 := by
  obtain ⟨v,t,e⟩ := accepted_incident (sample_rate zero_lt_one h).ne'
  have b := sample_relative h
  have g := (sample_lab h).2
  have f : Collision.labFrame (p,p) = v.frame := by
    rw [e]
    exact Collision.Frame.eq_of_lab _ _ rfl v.lab_eq.symm
  rw [Kernel.energy,f] at b
  have s : v.P = p+p := congrArg (fun u : Space × Space => u.1+u.2) e.symm
  have l : v.I ≤ 325 := by
    have j := v.lab_eq
    rw [← (Prod.mk.inj e).1,← (Prod.mk.inj e).2,Incident.lab] at j
    linarith only [g,j]
  rw [e,alpha_incident]
  exact backward_incident t b l (by rw [s,inner_add_left,m]; norm_num)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
