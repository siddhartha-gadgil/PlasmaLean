/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockSlots

/-! # One annular corrector for six independent rotation rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F : Phase → ℝ} {α : Fin 6 → ℝ} {γ : ℝ}

theorem Smooth.jump_rescale (a : Smooth F) (p : ∀ i, 0 ≤ α i) (g : 0 < γ) (z : Phase) :
    jump (fun i r => α i/r^3) γ F z =
      α z.2.1 * jump (fun _ r => 1/r^3) (α z.2.1 * γ) F z := by
  rcases (p z.2.1).eq_or_lt with h|h
  · obtain ⟨C,_,k⟩ := a.jump_estimate p ‖z.1‖ ‖z.2.2‖
    have b := k γ g z ⟨mem_closedBall_zero_iff.mpr le_rfl,mem_univ _,
      mem_closedBall_zero_iff.mpr le_rfl⟩
    rw [← h,zero_div,mul_zero,zero_mul,abs_nonpos_iff] at b
    rw [b,← h,zero_mul]
  unfold jump Bath.AngleTest.operator angularStep
  dsimp only
  rw [show 6*(α z.2.1 / ‖z.2.2‖^3)*γ =
    6*(1 / ‖z.2.2‖^3)*(α z.2.1 * γ) by ring]
  field_simp

theorem Annular.jump_six (a : Annular F) :
    ∃ B ≥ (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ γ > (0:ℝ), Bound (jump (fun i r => α i/r^3) γ F) (six α * B) := by
  obtain ⟨C,c,k⟩ := a.jump_bound (α:=fun _ => 1) (fun _ => zero_le_one)
  refine ⟨6*C,by positivity,?_⟩
  intro α p γ g
  have n : 0 ≤ six α := zero_le_one.trans (six_one p)
  refine Bound.separate (fun i => α i • jump (fun _ r => 1/r^3) (α i*γ) F)
    ?_ (a.toSmooth.jump_rescale p g)
  intro i
  rw [show six α * (6*C) / 6 = six α * C by ring]
  rcases (p i).eq_or_lt with h|h
  · rw [← h,zero_smul]
    exact ⟨MemLp.zero, by simpa [size] using mul_nonneg n c⟩
  apply ((k _ (mul_pos h g)).smul (α i)).mono
  rw [abs_of_pos h]
  exact mul_le_mul_of_nonneg_right (six_slot α i) c

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
