/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMultiplier

/-! # Weak pulled-back Neumann equation and derivative at a tangent reference field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory
open scoped RealInnerProductSpace

open scoped ShapeCoefficient
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set Space}

theorem multiplier_diff (D : Set Space) {A : X → ShapeCoefficient}
    (ca : ContDiffAt ℝ 1 A 0) :
    ContDiffAt ℝ 1 (multiplier D ∘ A) 0 ∧
      HasFDerivAt (multiplier D ∘ A) ((multiplier D).comp (fderiv ℝ A 0)) 0 :=
  ⟨(multiplier D).contDiff.contDiffAt.comp 0 ca,
    (multiplier D).hasFDerivAt.comp 0 (ca.differentiableAt one_ne_zero).hasFDerivAt⟩

/-- Here `A` represents the perturbation `I - det(DΦ) DΦ⁻¹ DΦ⁻ᵀ`, and
`b` includes the lifting of boundary data. -/
def PulledWeak (A : ShapeCoefficient) (b v : ShellL2 D) :=
  v ∈ gradientSpace D ∧ ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∫ x in D, ⟪v x,gradient φ x⟫) = ∫ x in D, ⟪b x + A x (v x),gradient φ x⟫

theorem pulled_iff (A : ShapeCoefficient) (b v : ShellL2 D) :
    PulledWeak A b v ↔ v = neumannProjection D (b + multiplier D A v) := by
  have m := (Lp.memLp b).add (coefficient_mem A v)
  have eq : m.toLp _ = b + multiplier D A v := by
    apply Lp.ext
    filter_upwards [m.coeFn_toLp,Lp.coeFn_add b (multiplier D A v),multiplier_apply A v]
      with x h e a
    rw [h,e,Pi.add_apply,Pi.add_apply,a]
  rw [← eq,neumannProjection_iff m]
  rfl

def pulledGradient (D : Set Space) (A : X → ShapeCoefficient) (b : X → ShellL2 D) :=
  CoilControl.Neumann.solve (neumannProjection D) (multiplier D ∘ A) b

theorem pulled_tangent {A : X → ShapeCoefficient} {b : X → ShellL2 D}
    (ca : ContDiffAt ℝ 1 A 0) (cb : ContDiffAt ℝ 1 b 0) (az : A 0 = 0) (bz : b 0 = 0) :
    ContDiffAt ℝ 1 (pulledGradient D A b) 0 ∧
      (∀ᶠ t in 𝓝 0, ∀ v : ShellL2 D, PulledWeak (A t) (b t) v ↔ v = pulledGradient D A b t) ∧
      pulledGradient D A b 0 = 0 ∧
      HasFDerivAt (pulledGradient D A b) ((neumannProjection D).comp (fderiv ℝ b 0)) 0 := by
  obtain ⟨c,e,a,d⟩ := CoilControl.Neumann.solve_tangent (neumannProjection D)
    (multiplier_diff D ca).1 cb (by rw [Function.comp_apply,az]; exact (multiplier D).map_zero) bz
  refine ⟨c,?_,a,d⟩
  filter_upwards [e] with t ht
  exact fun v => (pulled_iff (A t) (b t) v).trans (ht v)

theorem pulled_derivative_weak {A : X → ShapeCoefficient} {b : X → ShellL2 D}
    (ca : ContDiffAt ℝ 1 A 0) (cb : ContDiffAt ℝ 1 b 0) (az : A 0 = 0) (bz : b 0 = 0)
    (w : X) :
    fderiv ℝ (pulledGradient D A b) 0 w ∈ gradientSpace D ∧
    ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x in D, ⟪(fderiv ℝ (pulledGradient D A b) 0 w) x,gradient φ x⟫) =
      ∫ x in D, ⟪(fderiv ℝ b 0 w) x,gradient φ x⟫ := by
  rw [(pulled_tangent ca cb az bz).2.2.2.fderiv,ContinuousLinearMap.comp_apply]
  exact (neumannProjection_iff (Lp.memLp (fderiv ℝ b 0 w)) _).mp (by simp)

end PlasmaLean.Circular.Construction.Flow.Persist
