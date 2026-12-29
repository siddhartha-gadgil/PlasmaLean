/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptSplit

/-! # An angular measurement of the squared magnetic jump -/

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

/-- A sheet in the launch field. The unit normal points into the
first medium in the jump, consistently with `Sheet.directionalJump`. -/
structure Face where
  F : Map3
  n : Map3
  J : Map3
  c : ContDiff ℝ 2 F
  cn : Continuous n
  cj : Continuous J
  unit : ∀ q, ‖n q‖ = 1

namespace Face

variable (b : Face) {A : ℝ → Space → Space}

def grad (θ : Ray) (q : Plane) : Space :=
  (-⟪(θ:Space),b.n q⟫) • b.J q

def area : ℝ := ∫ q, faceJac b.F q * ‖b.J q‖ ^ 2 ∂cellMeasure

def loss (θ : Ray) : ℝ :=
  ∫ q, faceJac b.F q * (|⟪b.n q,(θ:Space)⟫| * ‖b.J q‖ ^ 2) ∂cellMeasure

def sample (A : ℝ → Space → Space) (t s : ℝ) (θ : Ray) (q : Plane) : ℝ :=
  faceJac b.F q * ⟪b.grad θ q,A t (b.F q - (s*t) • (θ:Space))⟫

theorem pair_cap (θ : Ray) (q : Plane) : |⟪(θ:Space),b.n q⟫| ≤ 1 := by
  refine (norm_inner_le_norm (𝕜:=ℝ) _ _).trans ?_
  rw [b.unit,mul_one]
  simp

theorem grad_cont (θ : Ray) : Continuous (b.grad θ) :=
  (continuous_const.inner (𝕜:=ℝ) b.cn).neg.smul b.cj

theorem jac : Continuous (faceJac b.F) := ConeGeometry.continuous_area b.c

theorem sample_control (a : Tests A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ s θ,
      Integrable (b.sample A t s θ) cellMeasure ∧
      ∀ᵐ q ∂cellMeasure, ‖b.sample A t s θ q‖ ≤ D := by
  obtain ⟨_,M,p,h⟩ := a.control
  obtain ⟨C,w,r⟩ := cap (b.jac.smul b.cj)
  refine ⟨C*M,mul_nonneg w p,fun t ht s θ => ?_⟩
  have z : ∀ᵐ q ∂cellMeasure, ‖b.sample A t s θ q‖ ≤ C*M := by
    filter_upwards [r] with q hq
    rw [sample,← real_inner_smul_left]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (h t ht _).1 (norm_nonneg _) w)
    rw [grad,smul_comm,norm_smul,norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (b.pair_cap θ q)).trans hq
  have u : Continuous (b.sample A t s θ) := b.jac.mul ((b.grad_cont θ).inner (𝕜:=ℝ)
    ((a.smooth t ht.1).continuous.comp (b.c.continuous.sub continuous_const)))
  exact ⟨(integrable_const _).mono' u.aestronglyMeasurable z,z⟩

end Face

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
