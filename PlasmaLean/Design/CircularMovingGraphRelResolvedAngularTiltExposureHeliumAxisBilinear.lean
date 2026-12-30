/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumScore

/-! # Polarization of the backward product current -/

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

variable {p q j e l : Space} {κ : ℝ} {f : ℝ → ℝ}
  {D T g : Space → ℝ} {P : Parameters} {u : Cell}

theorem Weight.paired_smul (w : Weight f) (r : ℝ) (j p q : Space) :
    paired f (r • j) p q = r^2 * paired f j p q := by
  rw [w.paired_eq,w.paired_eq]
  have h : factor (r • j) p q = r^2 * factor j p q := by
    simp only [factor,real_inner_smul_right]
    ring
  rw [h,mul_div_assoc,mul_assoc]

theorem Weight.paired_cov (w : Weight f) (R : Space ≃ₗᵢ[ℝ] Space) (j p q : Space) :
    paired f (R j) (R p) (R q) = paired f j p q := by
  rw [w.paired_eq,w.paired_eq,← map_add,beam_cov,R.norm_map]
  simp only [factor,R.inner_map_map,R.norm_map]

theorem Weight.paired_zero (w : Weight f) (p q : Space) :
    paired f 0 p q = 0 := by simp [w.paired_eq,factor]

/-- Polarization of the half-turn average, with the dipole and sensor
directions allowed to differ. -/
theorem Weight.difference (w : Weight f) (j e p q : Space) :
    (paired f (j+e) p q - paired f (j-e) p q)/4 =
      (⟪p,j⟫ * beam f e (p,q) + ⟪turn q p,j⟫ * beam f e (turn q p,q))/2 := by
  have h : turn q (p+q) = turn q p + q := by rw [map_add,turn_fixed]
  have a := beam_cov (turn q) f (p+q) p q
  rw [turn_fixed,h] at a
  have b : ‖turn q p+q‖ = ‖p+q‖ := by rw [← h,(turn q).norm_map]
  rw [w.paired_eq,w.paired_eq,w.axial p q e,w.axial (turn q p) q e,b,a]
  simp only [factor,inner_add_left,inner_add_right,inner_sub_right,turn_inner,
    real_inner_comm q p]
  ring

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
