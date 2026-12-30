/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPricePotential

/-! # A meridian branch avoiding an axial supporting cap -/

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


namespace Sensor
open Real Forms Contract

variable {Θ : ℝ → ℝ → ℝ}

def branch (Θ : ℝ → ℝ → ℝ) (σ : ℝ) (q : Plane) :=
  (⌊(Θ q.1 q.2 - σ)/(2*π)⌋:ℝ)

theorem branch_increment
    (p : PoloidalAngle v.v.S v.v.w (fun _ => 1) (fun _ => 0) Θ)
    (σ x y : ℝ) :
    branch Θ σ (x+2*π,y) = branch Θ σ (x,y) + 1 ∧
    branch Θ σ (x,y+2*π) = branch Θ σ (x,y) := by
  simp only [branch,p.wind_θ,p.wind_φ]
  have i : (Θ x y + 2*π - σ)/(2*π) = (Θ x y - σ)/(2*π) + 1 := by
    field_simp
    ring
  rw [i,Int.floor_add_one]
  simp

theorem branch_local (p : Continuous (fun q : Plane => Θ q.1 q.2)) {σ : ℝ} {q : Plane}
    (a : ∀ n : ℤ, Θ q.1 q.2 ≠ σ + (n:ℝ)*(2*π)) :
    branch Θ σ =ᶠ[𝓝 q] (fun _ => branch Θ σ q) := by
  let G := fun q : Plane => (Θ q.1 q.2 - σ)/(2*π)
  have c : Continuous G := (p.sub continuous_const).div_const _
  have l : (⌊G q⌋:ℝ) < G q := by
    refine lt_of_le_of_ne (Int.floor_le _) fun z => a ⌊G q⌋ ?_
    have h : Θ q.1 q.2 - σ = (⌊G q⌋:ℝ)*(2*π) := (div_eq_iff two_pi_pos.ne').mp z.symm
    exact sub_eq_iff_eq_add'.mp h
  filter_upwards [c.continuousAt.preimage_mem_nhds (Ioo_mem_nhds l (Int.lt_floor_add_one _))] with w b
  have h : G w ∈ Ioo (⌊G q⌋:ℝ) ((⌊G q⌋:ℝ)+1) := b
  exact congrArg Int.cast (show ⌊G w⌋ = ⌊G q⌋ from Int.floor_eq_iff.mpr ⟨h.1.le,h.2⟩)

theorem polar_point (p : PoloidalAngle v.v.S v.v.w (fun _ => 1) (fun _ => 0) Θ)
    (φ σ : ℝ) : ∃ x r, 0 < r ∧ v.v.S x φ - 1 = r * cos σ ∧ v.v.w x φ = r * sin σ := by
  obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos σ (Θ 0 φ)
  have g : σ - n • (2*π) ∈ Icc (Θ 0 φ) (Θ (2*π) φ) := by
    simpa only [zero_add] using
      (show σ - n • (2*π) ∈ Icc (Θ 0 φ) (Θ (0 + 2*π) φ) by
        rw [p.wind_θ]
        exact Ico_subset_Icc_self h)
  have d : Continuous (fun x => Θ x φ) :=
    p.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨x,_,h⟩ := intermediate_value_Icc two_pi_pos.le d.continuousOn g
  obtain ⟨r,l,u,b⟩ := p.polar x φ
  change Θ x φ = _ at h
  rw [h,Real.cos_periodic.sub_zsmul_eq] at u
  rw [sub_zero,h,Real.sin_periodic.sub_zsmul_eq] at b
  exact ⟨x,r,l,u,b⟩

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
