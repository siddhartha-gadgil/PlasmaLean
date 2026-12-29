/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitDefining
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitInitial

/-! # Uniform bounds for the gyro correction on a compact neighborhood -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}

variable {V D : Set Space} {h : Space → ℝ}

theorem smooth_local {g : Space → ℝ} (d : IsCompact D) (v : IsOpen V) (k : D ⊆ V)
    (a : ContDiffOn ℝ 1 g V) : ∃ G, LipschitzOnWith G g D := by
  obtain ⟨f,c,b,e⟩ := CurvedFace.cut_regular d v k (by norm_num) a
  have j : HasCompactSupport (fderiv ℝ f) := b.fderiv ℝ
  obtain ⟨C,l⟩ := j.isCompact.exists_bound_of_continuousOn
    (c.continuous_fderiv one_ne_zero).continuousOn
  have p : LipschitzWith C.toNNReal f := by
    refine lipschitzWith_of_nnNorm_fderiv_le (c.differentiable one_ne_zero) ?_
    intro z
    by_cases m : z ∈ tsupport (fderiv ℝ f)
    · exact (show ‖fderiv ℝ f z‖ ≤ (C.toNNReal:ℝ) from
        (l z m).trans (Real.le_coe_toNNReal _))
    rw [image_eq_zero_of_notMem_tsupport m,nnNorm_zero]
    exact bot_le
  refine ⟨C.toNNReal,?_⟩
  intro x hx y hy
  rw [← (e x hx).self_of_nhds,← (e y hy).self_of_nhds]
  exact p x y

theorem regular_corrector (v : IsOpen V) (m : ContDiffOn ℝ 1 B V) (b : ∀ x ∈ V, B x ≠ 0)
    (a : ContDiff ℝ 2 h) {x : Space} (k : x ∈ V) :
    ContDiffAt ℝ 1 (corrector B (gradient h)) x := by
  have u := (contDiffOn_cross m (gradient_test a).1.contDiffOn).contDiffAt (v.mem_nhds k)
  have j := (m.contDiffAt (v.mem_nhds k)).norm_sq ℝ
  have p : ‖B x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (b x k))
  exact (j.inv p).smul u

theorem corrector_bounds (d : IsCompact D) (v : IsOpen V) (k : D ⊆ V)
    (m : ContDiffOn ℝ 1 B V) (b : ∀ x ∈ V, B x ≠ 0) (a : ContDiff ℝ 2 h) :
    ∃ A ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ x ∈ D,
      ‖corrector B (gradient h) x‖ ≤ A ∧ ‖fderiv ℝ (corrector B (gradient h)) x‖ ≤ C := by
  have c (x) (p : x ∈ D) := regular_corrector v m b a (k p)
  obtain ⟨A,w⟩ := d.exists_bound_of_continuousOn
    (show ContinuousOn (corrector B (gradient h)) D from
      fun x p => (c x p).continuousAt.continuousWithinAt)
  obtain ⟨C,u⟩ := d.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ (corrector B (gradient h))) D from
      fun x p => ((c x p).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  exact ⟨|A|,abs_nonneg _,|C|,abs_nonneg _,
    fun x p => ⟨(w x p).trans (le_abs_self _),(u x p).trans (le_abs_self _)⟩⟩

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
