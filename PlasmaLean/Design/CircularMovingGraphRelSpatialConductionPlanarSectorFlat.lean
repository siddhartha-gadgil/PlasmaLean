/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorZero

/-! # A uniform angular profile with zero integrated normal weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}


open Forms Vacuum Design.RationalStellarator Rotation
open scoped NNReal
open PhaseData Fields.QSRank CurvedFace CoilControl.SmoothBoundary
variable {ρ : ℝ} {A B J : Space → Space}

/-- The profile is smooth and compactly supported even as a function on
the full real line. Its values on the cosine interval are constant. -/
theorem flat_profile :
    ∃ p : SectorProfile 8, ∀ β φ, p.angular β φ = (2*π)⁻¹ := by
  let b : ContDiffBump (1:ℝ) := ⟨2,4,by norm_num,by norm_num⟩
  have c : ContDiff ℝ 3 (b : ℝ → ℝ) := by simpa using b.contDiff (n:=3)
  have e (t : ℝ) : b (cos t)/(2*π) = (2*π)⁻¹ := by
    have h : cos t ∈ closedBall (1:ℝ) b.rIn := by
      rw [mem_closedBall,Real.dist_eq,abs_le]
      change -(2:ℝ) ≤ _ ∧ _ ≤ 2
      constructor <;> linarith [cos_le_one t,neg_one_le_cos t]
    rw [b.one_of_mem_closedBall h,one_div]
  refine ⟨⟨fun x => b x/(2*π),c.div_const _,fun _ => div_nonneg b.nonneg two_pi_pos.le,
    ?_,?_,?_⟩,fun β φ => e (φ-β)⟩
  · rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]
    positivity
  · intro x h
    have k : 4 ≤ dist x (1:ℝ) := by rw [Real.dist_eq]; linarith [neg_le_abs (x-1)]
    rw [b.zero_of_le_dist k,zero_div]
  simp_rw [e]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_inv_cancel₀ two_pi_pos.ne']

theorem flat_normal_zero (w : Device τ b) (p : SectorProfile ρ)
    (flat : ∀ β φ, p.angular β φ = (2*π)⁻¹) (β γ : ℝ) :
    (∫ q, normalWeight p β w.Ψ w.i q ∂angles.prod angles) = 0 ∧
    (∫ q, normalWeight p γ w.Ψ w.o q ∂angles.prod angles) = 0 := by
  simp only [normalWeight,flat,integral_const_mul,(normal_flux_zero w).1,
    (normal_flux_zero w).2,mul_zero,and_self]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
