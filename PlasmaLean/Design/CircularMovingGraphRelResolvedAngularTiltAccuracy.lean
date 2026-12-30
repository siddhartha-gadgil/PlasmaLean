/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxOperator

/-! # Accuracy and cutoff choices after the six angular rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

variable {m : Fin 6 → ℝ} {a : Symbol}

theorem choose_accuracy (α C : Fin 6 → ℝ) (ha : ∀ i, 0 ≤ α i)
    (pc : ∀ i, 0 ≤ C i) {ρ : ℝ} (p : 0 < ρ) :
    ∃ ε > (0:ℝ), ∀ i, (α i/ρ^3 + (α i/ρ^3)^2)*C i*ε ≤ 1 := by
  let B := fun i => (α i/ρ^3 + (α i/ρ^3)^2)*C i
  have b (i : Fin 6) : 0 ≤ B i := by
    have u := ha i
    have v := pc i
    unfold B
    positivity
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ B Finset.univ_nonempty
  have q := b i
  refine ⟨(1+B i)⁻¹,by positivity,?_⟩
  intro j
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  exact (hi j (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)

theorem choose_step {P : Fin 6 → ℝ → Prop}
    (h : ∀ i, ∃ x > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) x, P i δ) :
    ∃ x > (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) x, ∀ i, P i δ := by
  choose x p d using h
  obtain ⟨i,_,e⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  exact ⟨x i,p i,fun δ h j => d j δ ⟨h.1,h.2.trans (e j (Finset.mem_univ j))⟩⟩

theorem operator_cube (pm : ∀ i, 0 < m i) (e : Smooth a) {α : Fin 6 → ℝ}
    (ha : ∀ i, 0 ≤ α i) (L : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ i (w : Ray) (p : Space), p ≠ 0 → ‖p‖ ≤ L →
      ∀ δ > 0, |AngleTest.operator (normal m a i w) p (α i / ‖p‖^3) δ| ≤ B / ‖p‖^2 := by
  obtain ⟨B,b,g⟩ := normal_operator_box pm e ‖α‖ L
  have h (i : Fin 6) : α i ∈ Icc (0:ℝ) ‖α‖ :=
    ⟨ha i,(le_abs_self _).trans (norm_le_pi_norm α i)⟩
  refine ⟨B,b,?_⟩
  intro i w p np l
  exact g h rfl i w p (mem_closedBall_zero_iff.mpr l) np

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
