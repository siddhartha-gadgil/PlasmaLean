/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerShape

/-! # Rotationally invariant radial moments on a bounded momentum ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer

variable {μ : Measure Space} {w : Space → ℝ}

/-- Radial integration may use any finite spherical measure supported on
a bounded set. In particular the radial distribution may have atoms. -/
structure Radial (μ : Measure Space) (w : Space → ℝ) : Prop where
  spherical : Kernel.Spherical μ
  bounded : ∃ r : ℝ, ∀ᵐ u ∂μ, u ∈ closedBall (0:Space) r
  continuous : Continuous w
  invariant : ∀ (e : Space ≃ₗᵢ[ℝ] Space) u, w (e u) = w u

def axis : Fin 3 → Space := EuclideanSpace.basisFun (Fin 3) ℝ

theorem unit_axis (i : Fin 3) : ‖axis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i

theorem axis_sum (x : Space) : ∑ i, ⟪axis i,x⟫^2 = ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner x x)
  rw [pow_two]
  exact congrArg (· * ⟪axis i,x⟫) (real_inner_comm x (axis i))

def projection (μ : Measure Space) (w : Space → ℝ) (n : ℕ) (x : Space) :=
  ∫ u, w u * ⟪x,u⟫^n ∂μ

def radiusMoment (μ : Measure Space) (w : Space → ℝ) (n : ℕ) :=
  ∫ u, w u * ‖u‖^n ∂μ

theorem Radial.rotate (h : Radial μ w) (n : ℕ) (e : Space ≃ₗᵢ[ℝ] Space) (x : Space) :
    projection μ w n (e x) = projection μ w n x := by
  have l := (h.spherical e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun u => w u * ⟪e x,u⟫^n)
  simp only [h.invariant e,e.inner_map_map] at l
  exact l.symm

theorem Radial.project (h : Radial μ w) (n : ℕ) (x : Space) :
    projection μ w n x = ‖x‖^n * projection μ w n (axis 0) := by
  have k : ‖x‖ = ‖‖x‖ • axis 0‖ := by simp [norm_smul,unit_axis]
  have e := h.rotate n (ℝ ∙ (x - ‖x‖ • axis 0))ᗮ.reflection x
  rw [Submodule.reflection_sub k] at e
  rw [← e,projection,projection,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [real_inner_smul_left,mul_pow,mul_left_comm]

theorem Radial.odd (h : Radial μ w) {f : Space → ℝ} (s : ∀ u, f (-u) = -f u) :
    (∫ u, w u * f u ∂μ) = 0 := by
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have l := (h.spherical e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun u => w u * f u)
  simp only [h.invariant e] at l
  simp only [show ∀ u, e u = -u from fun _ => rfl,s,mul_neg,integral_neg] at l
  linarith only [l]

theorem Radial.integrable [IsFiniteMeasure μ] (h : Radial μ w)
    {f : Space → ℝ} (c : Continuous f) : Integrable f μ := by
  obtain ⟨r,p⟩ := h.bounded
  obtain ⟨C,t⟩ := (isCompact_closedBall (0:Space) r).exists_bound_of_continuousOn c.continuousOn
  exact (integrable_const C).mono' c.aestronglyMeasurable (p.mono t)

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
