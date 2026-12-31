/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdGradient

/-! # The cooling-dependent part of the gradient estimate -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

variable {θ : ℝ} {g : ℝ → ℝ}

/-- The cooling profile enters only through this scalar bound. -/
structure Scale (g : ℝ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  bounds : ∀ {θ}, θ ∈ Icc (0:ℝ) 1 → g θ ∈ Ioc (0:ℝ) 1
  price : ∀ {θ}, θ ∈ Ioc (0:ℝ) 1 → ∃ A : ℝ, 2 ≤ A ∧
    Mollifier.upper * Real.exp (-A) ≤ θ ∧ g θ * (2*A^2) ≤ C

theorem scale_of_cold (c : 40.5 ≤ C)
    (h : ∀ {θ}, θ ∈ Icc (0:ℝ) 1 → g θ ∈ Ioc (0:ℝ) 1)
    (m : ∀ {θ}, 0 < θ → θ ≤ 1/4 → g θ * (2*(3.1-Real.log θ)^2) ≤ C) :
    Scale g C := by
  refine ⟨by linarith,h,?_⟩
  intro θ t
  rcases le_total (1/4) θ with a|a
  · refine ⟨4.5,by norm_num,upper_warm.trans a,?_⟩
    linarith only [(h (Ioc_subset_Icc_self t)).2,c]
  have b := Real.log_nonpos t.1.le t.2
  refine ⟨3.1-Real.log θ,by linarith,?_,m t.1 a⟩
  refine (mul_le_mul_of_nonneg_right upper_le_exp (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show (3.1:ℝ) + -(3.1-Real.log θ) = Real.log θ from by ring,
    Real.exp_log t.1]

theorem scale_cold : Scale cold 40.5 := by
  apply scale_of_cold le_rfl cold_range
  intro θ p a
  have l := Real.log_nonpos p.le (show θ ≤ 1 from by linarith)
  have h : 1 ≤ 1 - Real.log θ := by linarith
  have i := one_le_pow₀ h (n:=2)
  have w : 3.1 - Real.log θ ≤ 4.5 * (1-Real.log θ)^3 := by
    linarith only [l,mul_le_mul_of_nonneg_right i (show 0 ≤ 1-Real.log θ from by linarith)]
  have s := pow_le_pow_left₀ (by linarith) w 2
  rw [cold_low a,inv_pow,inv_mul_le_iff₀ (by positivity)]
  linarith only [s]

theorem Scale.gradient (h : Scale g C) {O : Set Space}
    (b : Bornology.IsBounded O) (p : 0 < r) {z : Space}
    (t : θ ∈ Icc (0:ℝ) 1) (m : fraction r O z ≤ θ) :
    g θ * (r * ‖_root_.gradient (fraction r O) z‖) ≤ C * θ := by
  rcases t.1.eq_or_lt with e|e
  · have d : IsLocalMin (fraction r O) z :=
      (show IsMinOn (fraction r O) univ z from
        fun y _ => (m.trans e.ge).trans (Mollifier.range p _ y).1).isLocalMin univ_mem
    rw [_root_.gradient,d.fderiv_eq_zero,map_zero,norm_zero,mul_zero,mul_zero,← e,mul_zero]
  obtain ⟨A,a,k,l⟩ := h.price ⟨e,t.2⟩
  apply (mul_le_mul_of_nonneg_left (gradient_mass b p a m k) (h.bounds t).1.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right l e.le

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
