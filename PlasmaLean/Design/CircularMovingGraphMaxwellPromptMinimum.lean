/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptPositive

/-! # Sharpness of the local estimate and the measured power bound -/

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


open Bath.Burn.Rel.Mild.Pulse.Spatial

/-- Sharpness for a pair of tangential traces in a common direction.
This does not prescribe a winding realizing those values everywhere. -/
theorem attainable {M s : ℝ} (m : 0 < M) (p : 0 < s) (a : 2*s ≤ M^2)
    {u : Space} (h : ‖u‖ = 1) :
    let A := Real.sqrt (M^2 - 2*s) • u
    let B := M • u
    ‖B‖ = M ∧ ‖B‖^2 - ‖A‖^2 = 2*s ∧ ‖A-B‖ = minimumJump M s := by
  dsimp only
  rw [norm_smul,norm_smul,h,mul_one,mul_one,Real.norm_of_nonneg m.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (sub_nonneg.mpr a),norm_sub_rev,
    ← sub_smul,norm_smul,h,mul_one,← minimumJump,Real.norm_of_nonneg (minimumJump_pos m p).le]
  exact ⟨rfl,by ring,rfl⟩

/-- An SI lower bound on the common initial energy slope. Both caps
apply to the reference field in the normalized pressure equations. -/
theorem power_bound (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (pm : 0 < μ) (dp : p₂ < p₁) (p : 0 < p₂) {M N : ℝ} (m : 0 < M) (n : 0 < N)
    (b : capped v H M N) (L : ℝ) :
    Distributed.jouleUnit * (L^2 *
      (sheetArea (torusMap v.R v.z) * minimumJump M (μ*(p₁-p₂)) ^ 2 +
       sheetArea (torusMap v.S v.w) * minimumJump N (μ*p₂) ^ 2) / 4)
      ≤ Distributed.jouleUnit * coefficient v H L := by
  obtain ⟨r,s⟩ := jump_estimates u pm dp p m n b
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add r s) (sq_nonneg L))
      (by norm_num)) Distributed.jouleUnit_pos.le


end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
