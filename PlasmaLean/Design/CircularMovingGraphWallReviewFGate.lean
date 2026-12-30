/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFLipschitz

/-! # An interior cutoff with uniformly controlled advection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

variable {x : Space} {t : ℝ} {L : ℝ≥0} {b : Space → Space}

def gate (t : ℝ) (x : Space) := smoothTransition (t⁻¹ * x 2 - 1)

theorem gate_regular (t : ℝ) : ContDiff ℝ 1 (gate t) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul axis.contDiff).sub contDiff_const)

theorem gate_norm (t : ℝ) (x : Space) : ‖gate t x‖ ≤ 1 := by
  rw [gate,Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

theorem gate_inside (p : 0 < t) : tsupport (gate t) ⊆ H := by
  have e : IsClosed {x : Space | t ≤ x 2} := isClosed_le continuous_const axis.continuous
  refine Subset.trans (closure_minimal ?_ e) ?_
  · intro y hy
    change t ≤ y 2
    by_contra! n
    apply hy
    apply smoothTransition.zero_of_nonpos
    rw [sub_nonpos,inv_mul_le_iff₀ p,mul_one]
    exact n.le
  · exact fun _ h => lt_of_lt_of_le p h

theorem gate_one (p : 0 < t) (a : 2*t < x 2) :
    gate t x = 1 ∧ fderiv ℝ (gate t) x = 0 := by
  have h : gate t =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [(isOpen_lt continuous_const axis.continuous).mem_nhds
      (show x ∈ {y : Space | 2*t < axis y} from a)] with y hy
    apply smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le,le_inv_mul_iff₀ p]
    change 2*t < y 2 at hy
    linarith
  exact ⟨h.eq_of_nhds,by rw [h.fderiv_eq,fderiv_const_apply]⟩

theorem gate_limit (a : x ∈ H) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), gate t x = 1 ∧ fderiv ℝ (gate t) x = 0 := by
  have p : 0 < x 2 := a
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos p))] with t ht kt
  exact gate_one ht (by change t < x 2 / 2 at kt; linarith)

theorem Tangent.gate_bound (h : Tangent L b) :
    ∃ C : ℝ, ∀ t > (0:ℝ), ∀ x ∈ H, ‖fderiv ℝ (gate t) x (b x)‖ ≤ C := by
  have c : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  obtain ⟨M,k⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (c.continuous_fderiv one_ne_zero).continuousOn
  have pm : 0 ≤ M := (norm_nonneg _).trans (k 0 (by constructor <;> norm_num))
  refine ⟨M * (2*L),?_⟩
  intro t p x a
  have px : 0 < x 2 := a
  by_cases n : 2*t < x 2
  · rw [(gate_one p n).2]
    change ‖(0:ℝ)‖ ≤ _
    rw [norm_zero]
    positivity
  let g := fun y : Space => t⁻¹ * y 2 - 1
  have d : HasFDerivAt g (t⁻¹ • axis) x :=
    (axis.hasFDerivAt.const_mul _).sub_const _
  have z : g x ∈ Icc (-1:ℝ) 1 := by
    unfold g
    constructor
    · linarith [mul_pos (inv_pos.mpr p) px]
    · rw [sub_le_iff_le_add,inv_mul_le_iff₀ p]
      linarith
  have f : ‖(t⁻¹ • axis) (b x)‖ ≤ 2 * L := by
    change ‖t⁻¹ * b x 2‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr p).le,Real.norm_eq_abs,inv_mul_le_iff₀ p]
    exact (h.normal px.le).trans (by nlinarith [L.coe_nonneg])
  change ‖fderiv ℝ (smoothTransition ∘ g) x (b x)‖ ≤ _
  rw [((c.differentiable one_ne_zero _).hasFDerivAt.comp _ d).fderiv]
  exact ((fderiv ℝ smoothTransition (g x)).le_opNorm _).trans
    (mul_le_mul (k _ z) f (norm_nonneg _) pm)

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
