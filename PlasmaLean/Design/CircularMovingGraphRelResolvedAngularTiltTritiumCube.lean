/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumMode

/-! # The exact dipole inverse is twice differentiable through zero momentum -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

open Bath Column.Change

def high (L : ℝ) : ContDiffBump (0:ℝ) :=
  ⟨(|L|+1)^2,(|L|+2)^2,by positivity,by nlinarith [abs_nonneg L]⟩

def velocity (L : ℝ) (i : Fin 6) (E p : Space) :=
  high L (‖p‖^2) * ⟪Average.V (masses i) p,E⟫

def cube (L : ℝ) (i : Fin 6) (E p : Space) :=
  (-(‖p‖^3)/2) * velocity L i E p

variable (L : ℝ) (i : Fin 6) (E : Space)

theorem velocity_smooth : ContDiff ℝ ∞ (velocity L i E) :=
  ((high L).contDiff.comp (contDiff_id.norm_sq ℝ)).mul
    ((V_smooth (masses_pos i)).inner ℝ contDiff_const)

theorem velocity_compact : HasCompactSupport (velocity L i E) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space) (|L|+2))
  intro p hp
  have h : |L|+2 < ‖p‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hp)
  rw [velocity,(high L).zero_of_le_dist,zero_mul]
  rw [dist_zero_right,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by positivity : 0 ≤ |L|+2) h.le 2

theorem cube_smooth : ContDiff ℝ 2 (cube L i E) := by
  have m : ContDiff ℝ 2 (fun p : Space => ‖p‖^3) := by
    simpa using
      (TauCeti.contDiff_norm_rpow_of_lt (E:=Space) (k:=2) (p:=((3:ℕ):ℝ)) (by norm_num))
  exact (m.neg.div_const 2).mul ((velocity_smooth L i E).of_le (by simp))

theorem cube_compact : HasCompactSupport (cube L i E) :=
  (velocity_compact L i E).mul_left

theorem cube_image : Image (cube L i E) (velocity L i E) := by
  intro p
  let k := (-(‖p‖^3)/2) * high L (‖p‖^2) * (Collision.H (masses i) p)⁻¹
  have e (v : Space) (h : ‖v‖ = ‖p‖) : cube L i E v = k * Harmonic.linear E v := by
    simp only [cube,velocity,Average.V,real_inner_smul_left,k,Collision.H,h,Harmonic.linear,mul_assoc]
  have d (j : Fin 3) : AngleTest.curve (cube L i E) j p =
      AngleTest.curve (fun v => k * Harmonic.linear E v) j p :=
    funext fun s => e _ ((axisRotation j s).norm_map _)
  have u : AngleTest.lap (cube L i E) p =
      AngleTest.lap (fun v => k * Harmonic.linear E v) p := by simp only [AngleTest.lap,d]
  rw [u,lap_const,Harmonic.linear_lap,show ⟪p,E⟫ = Harmonic.linear E p from rfl,mul_left_comm k,
    ← e p rfl,cube]
  by_cases n : p = 0
  · simp [n,velocity,Average.V]
  have x := norm_ne_zero_iff.mpr n
  field_simp

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
