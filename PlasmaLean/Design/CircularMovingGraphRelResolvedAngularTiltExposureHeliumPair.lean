/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAngle
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumBeam

/-! # A second rotation around the triton momentum eliminates possible sign cancellations -/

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

def paired (f : ℝ → ℝ) (j p q : Space) :=
  (⟪p,j⟫ * beam f j (p,q) + ⟪turn q p,j⟫ * beam f j (turn q p,q))/2

def factor (j p q : Space) :=
  let a := ⟪p,q⟫ / ‖q‖^2
  (⟪p,j⟫ - a * ⟪q,j⟫)^2 + a*(1+a)*⟪q,j⟫^2

theorem Weight.paired_eq (w : Weight f) (j p q : Space) :
    paired f j p q = factor j p q / ‖p+q‖^2 * beam f (p+q) (p,q) := by
  have h : turn q (p+q) = turn q p + q := by rw [map_add,turn_fixed]
  have b := beam_cov (turn q) f (p+q) p q
  rw [turn_fixed,h] at b
  have k : ‖turn q p + q‖ = ‖p+q‖ := by rw [← h,(turn q).norm_map]
  rw [paired,w.axial p q j,w.axial (turn q p) q j,k,b,inner_add_left,inner_add_left,
    turn_inner,real_inner_comm p q]
  unfold factor
  ring

theorem paired_pos (h : 0 < ⟪p,q⟫) : 0 < ‖p+q‖^2 ∧ 0 < ⟪p,q⟫ / ‖q‖^2 := by
  constructor
  · rw [norm_add_sq_real]
    positivity
  have n : q ≠ 0 := by rintro rfl; simp at h
  positivity

theorem factor_nonneg (h : 0 < ⟪p,q⟫) (j : Space) : 0 ≤ factor j p q := by
  have m := (paired_pos h).2
  unfold factor
  dsimp only
  positivity

theorem Weight.paired_nonpos (w : Weight f) (a : accepted c (p,q) ≠ 0) (j : Space) :
    paired f j p q ≤ 0 := by
  rw [w.paired_eq]
  by_cases h : 0 < ⟪p,q⟫
  · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (factor_nonneg h j) (sq_nonneg _))
      (w.beam_nonpos a)
  rw [w.zero_of_not_aligned a h,mul_zero]

theorem paired_strict (a : accepted c (p,q) ≠ 0) (j₀ : ⟪q,j⟫ ≠ 0)
    (m : kinetic (Local.alpha (p,q) o) < 1950) : paired lowBand j p q < 0 := by
  have t := (low a (by linarith only [m] : kinetic (Local.alpha (p,q) o) < 2000)).1
  obtain ⟨k,l⟩ := paired_pos t
  rw [lowBand_weight.paired_eq]
  refine mul_neg_of_pos_of_neg (div_pos ?_ k) (beam_strict a m)
  unfold factor
  dsimp only
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity)
    (sq_pos_of_ne_zero j₀))

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
