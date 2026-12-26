/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingStackIncident

/-! # Weak Neumann solver in the completed gradient space

The test functions are compactly supported on all of space. Their restrictions
are allowed to have nonzero trace on the boundary of the integration domain.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields MeasureTheory
open scoped RealInnerProductSpace

theorem test_gradient_mem (D : Set Space) {φ : Space → ℝ} (c : ContDiff ℝ 2 φ)
    (k : HasCompactSupport φ) : MemLp (gradient φ) 2 (volume.restrict D) := by
  have kc : HasCompactSupport (gradient φ) := by
    refine (k.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [gradient,hx]
  exact ((gradient_test c).1.continuous.memLp_of_hasCompactSupport kc).restrict D

def testGradients (D : Set Space) : Set (ShellL2 D) :=
  {w | ∃ (φ : Space → ℝ) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ),
    (test_gradient_mem D c k).toLp (gradient φ) = w}

def gradientSpace (D : Set Space) : Submodule ℝ (ShellL2 D) :=
  (Submodule.span ℝ (testGradients D)).topologicalClosure

instance gradientSpace_complete (D : Set Space) : CompleteSpace (gradientSpace D) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def neumannProjection (D : Set Space) : ShellL2 D →L[ℝ] ShellL2 D :=
  (gradientSpace D).starProjection

theorem neumannProjection_norm (D : Set Space) : ‖neumannProjection D‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (gradientSpace D).norm_starProjection_apply_le x

variable {D : Set Space} {B : Space → Space}

theorem neumannProjection_iff (m : MemLp B 2 (volume.restrict D)) (v : ShellL2 D) :
    v = neumannProjection D (m.toLp B) ↔
      v ∈ gradientSpace D ∧ ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in D, ⟪v x,gradient φ x⟫) = ∫ x in D, ⟪B x,gradient φ x⟫ := by
  let b := m.toLp B
  have pair {φ : Space → ℝ} (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) :
      ((∫ x in D, ⟪v x,gradient φ x⟫) = ∫ x in D, ⟪B x,gradient φ x⟫) ↔
      ⟪b - v,(test_gradient_mem D c k).toLp (gradient φ)⟫ = 0 := by
    have eq : (∫ x in D, ⟪b x,gradient φ x⟫) = ∫ x in D, ⟪B x,gradient φ x⟫ :=
      integral_congr_ae (m.coeFn_toLp.mono fun x e => by dsimp only [b]; rw [e])
    rw [inner_sub_left,shell_inner,shell_inner,eq,sub_eq_zero,eq_comm]
  constructor
  · intro e
    refine ⟨e.symm ▸ (gradientSpace D).starProjection_apply_mem b,fun φ c k => ?_⟩
    apply (pair c k).mpr
    rw [e]
    have mem : (test_gradient_mem D c k).toLp (gradient φ) ∈ gradientSpace D :=
      (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨φ,c,k,rfl⟩)
    exact Submodule.inner_left_of_mem_orthogonal mem
      (Submodule.sub_starProjection_mem_orthogonal (K := gradientSpace D) b)
  · rintro ⟨hv,h⟩
    symm
    apply Submodule.eq_starProjection_of_mem_orthogonal hv
    have incl : Submodule.span ℝ (testGradients D) ≤ (ℝ ∙ (b-v))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨φ,c,k,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ((pair c k).mp (h φ c k))
    have inc : gradientSpace D ≤ (ℝ ∙ (b-v))ᗮ :=
      closure_minimal incl (Submodule.isClosed_orthogonal _)
    exact fun w hw => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (inc hw)

theorem weak_neumann (m : MemLp B 2 (volume.restrict D)) :
    ∃ v : ShellL2 D, v ∈ gradientSpace D ∧ ‖v‖ ≤ ‖m.toLp B‖ ∧
      (∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x in D, ⟪v x,gradient φ x⟫) = ∫ x in D, ⟪B x,gradient φ x⟫) ∧
      (∀ w : ShellL2 D, w ∈ gradientSpace D →
        (∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          (∫ x in D, ⟪w x,gradient φ x⟫) = ∫ x in D, ⟪B x,gradient φ x⟫) → w = v) := by
  obtain ⟨mem,eq⟩ := (neumannProjection_iff m _).mp rfl
  exact ⟨_,mem,(gradientSpace D).norm_starProjection_apply_le _,eq,
    fun w hw h => (neumannProjection_iff m w).mpr ⟨hw,h⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist
