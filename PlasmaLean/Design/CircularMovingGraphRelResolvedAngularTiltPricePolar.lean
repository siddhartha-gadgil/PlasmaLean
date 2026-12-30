/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceJump

/-! # Height caps and a single-valued branch on an auxiliary marked torus -/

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

namespace Collar
open Design.RationalStellarator Newton
open scoped Manifold

variable {R z S w : ℝ → ℝ → ℝ} {K : Plane → Space} {P : Plane → ℝ}
variable {Ω : Set Space} {G Y : Space → Space} {a b c r s κ ξ η : ℝ}

variable {Θ : ℝ → ℝ → ℝ}

theorem branch_increment
    (p : PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ)
    (σ x y : ℝ) :
    branch Θ σ (x+2*π,y) = branch Θ σ (x,y) + 1 ∧
    branch Θ σ (x,y+2*π) = branch Θ σ (x,y) := by
  simp only [branch,p.wind_θ,p.wind_φ]
  have i : (Θ x y + 2*π - σ)/(2*π) = (Θ x y - σ)/(2*π) + 1 := by
    field_simp
    ring
  rw [i,Int.floor_add_one]
  simp

theorem polar_point (p : PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ)
    (φ σ : ℝ) : ∃ x r, 0 < r ∧ R x φ - 1 = r * cos σ ∧ z x φ = r * sin σ := by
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
theorem height_formula (e : Space) (x y : ℝ) :
    ⟪e,Forms.torusMap R z (x,y)⟫ = centerHeight e y + (R x y - 1) * centerHeight e y +
      z x y * e 2 := by
  simp [Forms.torusMap,cylPoint,PiLp.inner_apply,Fin.sum_univ_three,centerHeight]
  ring

/-- The cut is in the vertical half-ray pointing away from the
supporting plane. Every point higher than the marked circle avoids
all its translates on the universal covering plane. -/
theorem cap_cut {e : Space} (n : ‖e‖ = 1) {Θ : ℝ → ℝ → ℝ}
    (p : PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ) :
    ∃ a σ : ℝ, (∃ q, a < ⟪e,Forms.torusMap R z q⟫) ∧
    ∀ q, a < ⟪e,Forms.torusMap R z q⟫ → ∀ m : ℤ, Θ q.1 q.2 ≠ σ + (m:ℝ)*(2*π) := by
  obtain ⟨φ,b,u⟩ := circle_max n
  obtain ⟨σ,l,r⟩ : ∃ σ : ℝ, cos σ = 0 ∧ sin σ * e 2 ≤ 0 := by
    by_cases a : e 2 ≤ 0
    · exact ⟨π/2,cos_pi_div_two,by simpa using a⟩
    exact ⟨-(π/2),by simp,by simpa using (not_le.mp a).le⟩
  refine ⟨centerHeight e φ,σ,?_,?_⟩
  · rcases u with h|h
    · obtain ⟨x,r,k,g,f⟩ := polar_point p φ 0
      refine ⟨(x,φ),?_⟩
      rw [height_formula,g,f,cos_zero,sin_zero]
      linarith [mul_pos k h]
    obtain ⟨s,l,d⟩ : ∃ s : ℝ, cos s = 0 ∧ 0 < sin s * e 2 := by
      rcases lt_or_gt_of_ne h with a|a
      · exact ⟨-(π/2),by simp,by simpa using a⟩
      exact ⟨π/2,cos_pi_div_two,by simpa using a⟩
    obtain ⟨x,r,k,g,f⟩ := polar_point p φ s
    refine ⟨(x,φ),?_⟩
    rw [height_formula,g,f,l]
    linarith [mul_pos k d]
  rintro ⟨x,y⟩ t m w
  obtain ⟨ρ,a,k,d⟩ := p.polar x y
  change Θ x y = _ at w
  rw [w,cos_add_int_mul_two_pi,l,mul_zero] at k
  rw [sub_zero,w,sin_add_int_mul_two_pi] at d
  rw [height_formula,k,d] at t
  linarith only [t,b y,mul_nonpos_of_nonneg_of_nonpos a.le r]

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
