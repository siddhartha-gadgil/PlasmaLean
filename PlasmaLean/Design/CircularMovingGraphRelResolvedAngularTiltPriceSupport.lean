/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceCut

/-! # Height above the marked circle forces a single meridian branch -/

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

def centerHeight (e : Space) (φ : ℝ) := e 0 * cos φ + e 1 * sin φ

theorem circle_max {e : Space} (n : ‖e‖ = 1) :
    ∃ φ, (∀ y, centerHeight e y ≤ centerHeight e φ) ∧ (0 < centerHeight e φ ∨ e 2 ≠ 0) := by
  have c : Continuous (centerHeight e) := by unfold centerHeight; fun_prop
  have p : Function.Periodic (centerHeight e) (2*π) := by
    intro y
    simp [centerHeight]
  obtain ⟨φ,_,l⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr two_pi_pos.le) c.continuousOn
  have b (y : ℝ) : centerHeight e y ≤ centerHeight e φ := by
    obtain ⟨m,h,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
    rw [zero_add] at h
    exact (p.sub_zsmul_eq (x:=y) m).symm.trans_le (l (Ico_subset_Icc_self h))
  refine ⟨φ,b,?_⟩
  by_contra! h
  have h₀ := b 0
  have h₁ := b π
  have h₂ := b (π/2)
  have h₃ := b (-(π/2))
  simp [centerHeight] at h₀ h₁ h₂ h₃ h
  have z : e = 0 := by
    ext i
    fin_cases i <;> simp <;> linarith
  simp [z] at n

theorem height_formula (v : Device τ β) (e : Space) (x y : ℝ) :
    linearHeight v e (x,y) = centerHeight e y + (v.v.S x y - 1) * centerHeight e y +
      v.v.w x y * e 2 := by
  simp [linearHeight,chart,Forms.torusMap,cylPoint,PiLp.inner_apply,Fin.sum_univ_three,centerHeight]
  ring

/-- The cut is in the vertical half-ray pointing away from the
supporting plane. Every point higher than the marked circle avoids
all its translates on the universal covering plane. -/
theorem cap_cut {e : Space} (n : ‖e‖ = 1) {Θ : ℝ → ℝ → ℝ}
    (p : PoloidalAngle v.v.S v.v.w (fun _ => 1) (fun _ => 0) Θ) :
    ∃ a σ : ℝ, (∃ q, a < linearHeight v e q) ∧
    ∀ q, a < linearHeight v e q → ∀ m : ℤ, Θ q.1 q.2 ≠ σ + (m:ℝ)*(2*π) := by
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

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
