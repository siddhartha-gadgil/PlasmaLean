/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptVessel

/-! # A sharp minimum magnetic jump for a prescribed pressure drop -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

open Forms Contract
open scoped Classical
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}


/-- The value for parallel fields when the lower-pressure side saturates
the cap. Here s is permeability times the pressure drop. -/
def minimumJump (M s : ℝ) := M - Real.sqrt (M^2 - 2*s)

theorem minimumJump_pos {M s : ℝ} (m : 0 < M) (p : 0 < s) :
    0 < minimumJump M s :=
  sub_pos.mpr ((Real.sqrt_lt' m).mpr (by linarith))

theorem minimumJump_lower {M s : ℝ} (m : 0 < M)
    (a : 2*s ≤ M^2) : s/M ≤ minimumJump M s := by
  unfold minimumJump
  have g := Real.sq_sqrt (sub_nonneg.mpr a)
  rw [div_le_iff₀ m]
  nlinarith [sq_nonneg (M - Real.sqrt (M^2-2*s))]

theorem pressure_jump {a b : Space} {M s : ℝ} (p : 0 < s)
    (e : ‖b‖^2 - ‖a‖^2 = 2*s) (h : ‖b‖ ≤ M) :
    2*s ≤ M^2 ∧ minimumJump M s ≤ ‖a-b‖ := by
  have le : ‖a‖ ≤ ‖b‖ := by nlinarith [norm_nonneg b]
  have g := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le)
  refine ⟨by nlinarith [norm_nonneg a],?_⟩
  rw [norm_sub_rev]
  apply le_trans _ (norm_sub_norm_le b a)
  rw [minimumJump,sub_le_comm]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem pressure_drops (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (q : Plane) :
    ‖v.G (torusMap v.R v.z q)‖^2 - ‖v.F (torusMap v.R v.z q)‖^2 = 2*(μ*(p₁-p₂)) ∧
    ‖H (torusMap v.S v.w q) + v.correction.Y (torusMap v.S v.w q)‖^2 -
      ‖v.G (torusMap v.S v.w q)‖^2 = 2*(μ*p₂) := by
  obtain ⟨pl,_,⟨Ω,vac,sub,eq⟩,ji,jo⟩ := u.pressure
  have ev (x : ↥K) : jetValue j x = H x := by rw [eq,jetValue_vacuum vac sub]
  have w := v.trace₄ q
  rw [ev] at w
  have jmp {p s : ℝ} {a b : Space} (e : ‖b‖^2 - ‖a‖^2 = 2*(μ*(p-s)/l^2)) :
      ‖l • b‖^2 - ‖l • a‖^2 = 2*(μ*(p-s)) := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg pl.le,mul_pow,mul_pow,← mul_sub,e]
    field_simp
  rw [w,v.trace₁,v.trace₂,v.trace₃,jmp (ji q),jmp (jo q),sub_zero]
  exact ⟨rfl,rfl⟩


end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
