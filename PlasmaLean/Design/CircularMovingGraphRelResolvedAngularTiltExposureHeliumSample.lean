/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPair

/-! # An explicit aligned incident pair in the physical channel -/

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

open Rel.Collision (H H_sq H_pos)

/-- The upper incident cut also holds at a momentum scale as low as 0.99. -/
theorem sample_windows (l : ℝ) (m : 0.99 ≤ l) (h : ‖p‖ = 27000) :
    Local.quadratic Collision.D (l⁻¹ • p) ≤ 199 ∧ Local.quadratic Collision.T (l⁻¹ • p) ≤ 199 := by
  have g : 0 < l := by linarith only [m]
  have k : ‖l⁻¹ • p‖ ≤ 27300 := by
    rw [norm_smul,h,Real.norm_of_nonneg (inv_pos.mpr g).le,inv_mul_le_iff₀ g]
    linarith only [m]
  have n : ‖l⁻¹ • p‖^2 ≤ 27300^2 := pow_le_pow_left₀ (norm_nonneg _) k _
  exact ⟨(div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) Collision.positive.1)).mpr
    (by linarith only [n,Collision.masses.1]),
    (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) Collision.positive.2.1)).mpr
    (by linarith only [n,Collision.masses.2.1])⟩

theorem sample_lab (h : ‖p‖ = 27000) :
    H Collision.D p + H Collision.T p ∈ Icc (Collision.M + 323) (Collision.M + 325) := by
  have d : Collision.D ∈ Ioo (1875600:ℝ) 1875700 := by
    norm_num [Collision.D,restEnergy,Bosch.D]
  have k : Collision.T ∈ Ioo (2808900:ℝ) 2809000 := by
    norm_num [Collision.T,restEnergy,Bosch.Tm]
  have a := H_pos Collision.positive.1 p
  have b := H_pos Collision.positive.2.1 p
  have i := H_sq Collision.D p
  have j := H_sq Collision.T p
  rw [h] at i j
  have l := Collision.positive.1
  have r := Collision.positive.2.1
  have u : Collision.D + 194 ≤ H Collision.D p :=
    (sq_le_sq₀ (by positivity) a.le).mp (by linarith only [d.2,i])
  have v : Collision.T + 129 ≤ H Collision.T p :=
    (sq_le_sq₀ (by positivity) b.le).mp (by linarith only [k.2,j])
  have g : H Collision.D p ≤ Collision.D + 195 :=
    (sq_le_sq₀ a.le (by positivity)).mp (by linarith only [d.1,i])
  have m : H Collision.T p ≤ Collision.T + 130 :=
    (sq_le_sq₀ b.le (by positivity)).mp (by linarith only [k.1,j])
  unfold Collision.M
  constructor <;> linarith only [u,v,g,m]

theorem sample_relative (h : ‖p‖ = 27000) : Kernel.energy (p,p) ∈ Icc (11:ℝ) 15 := by
  have u := (Collision.labFrame (p,p)).shell
  change (H Collision.D p + H Collision.T p)^2 = (Collision.labFrame (p,p)).W^2 + ‖p+p‖^2 at u
  rw [← two_smul ℝ p,norm_smul,h,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at u
  obtain ⟨l,g⟩ := sample_lab h
  have m := Collision.M_pos
  have f := (Collision.labFrame (p,p)).center_pos
  have s := pow_le_pow_left₀ (by positivity) l 2
  have t := pow_le_pow_left₀ (by linarith only [m,l]) g 2
  unfold Kernel.energy
  constructor
  · rw [le_sub_iff_add_le]
    exact (sq_le_sq₀ (by positivity) f.le).mp
      (by linarith only [s,u,Collision.masses.2.2.1.1])
  rw [sub_le_iff_le_add]
  exact (sq_le_sq₀ f.le (by positivity)).mp
    (by linarith only [t,u,Collision.masses.2.2.1.2])

theorem sample_rate (hc : 0 < c) (h : ‖p‖ = 27000) : 0 < accepted c (p,p) := by
  have e := sample_relative h
  have m : 0 < Kernel.energy (p,p) := by linarith only [e.1]
  have s : 0 < Kernel.sigma c (Kernel.energy (p,p)) := by
    have g := denominator_pos m.le m.le (by linarith only)
    unfold Kernel.sigma Bosch.numerator
    positivity
  have t : 0 < Kernel.flux (p,p) :=
    mul_pos (by norm_num) (div_pos (Real.sqrt_pos.mpr (flux_radicand m))
      (mul_pos (H_pos Collision.positive.1 p) (H_pos Collision.positive.2.1 p)))
  have k := sample_windows 1 (by norm_num) h
  rw [inv_one,one_smul] at k
  change 0 < Bath.Burn.window (Local.quadratic Collision.D p) * Bath.Burn.window (Local.quadratic Collision.T p) * nuclear c (p,p)
  rw [nuclear,gate_full (show Kernel.energy (p,p) ∈ Icc (9:ℝ) 81 from
    ⟨by linarith only [e.1],by linarith only [e.2]⟩),Bath.Burn.window,Bath.Burn.window,
    Real.smoothTransition.one_of_one_le (by linarith only [k.1] : 1 ≤ 200-Local.quadratic Collision.D p),
    Real.smoothTransition.one_of_one_le (by linarith only [k.2] : 1 ≤ 200-Local.quadratic Collision.T p)]
  simpa only [one_mul] using mul_pos s t

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
