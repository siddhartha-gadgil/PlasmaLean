/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRaySurface

/-! # Uniform smallness of the stress relative to the launch pressure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank

open PhaseData Dilute.FirstFlux Forms CoilControl CoilControl.SmoothBoundary CurvedFace Mollifier Mollifier.Residual

variable {τ β : ℝ} {v : Device τ β} {u : Traces v} {J : Gaps u}
  {P : Profiles J} {r M : ℝ} {W : Set Space}


theorem Relative.increase {θ φ : Space → ℝ} {f : Space → Space}
    (h : Relative W θ r M f) (m : 0 ≤ M) (p : 0 ≤ r) (i : ∀ x, θ x ≤ φ x) :
    Relative W φ r M f := by
  obtain ⟨S,a,b,t⟩ := h
  refine ⟨S,a,b,?_⟩
  intro x e k
  obtain ⟨l,d⟩ := t x e k
  exact ⟨l.trans (mul_le_mul_of_nonneg_left (i x) (mul_nonneg m p)),d⟩

theorem pressure (J : Gaps u) (p : 0 < r) (x : Space) :
    fraction r (outsideRegion v) x ≤ J.pressure r x := by
  obtain ⟨K,_,a⟩ := J.first.uniform
  obtain ⟨D,_,b⟩ := J.last.uniform
  have t := trial_bound (a:=32) (b:=28.8) v.v.dom.nested
    (a _ (le_max_left K D)) (b _ (le_max_right K D)) p x
  exact (le_mul_of_one_le_left (Mollifier.range p (outsideRegion v) x).1
    (by norm_num : (1:ℝ) ≤ min 32 28.8)).trans t.1

theorem all_vectors {S : Space →ₗ[ℝ] Space} {C : ℝ} (h : ∀ e, ‖e‖ ≤ 1 → ‖S e‖ ≤ C)
    (e : Space) : ‖S e‖ ≤ C*‖e‖ := by
  by_cases z : e = 0
  · simp [z]
  have p := norm_pos_iff.mpr z
  have t := h (‖e‖⁻¹ • e) (by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg p.le,inv_mul_cancel₀ p.ne'])
  rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg p.le] at t
  rw [mul_comm]
  exact (inv_mul_le_iff₀ p).mp t

theorem Relative.correction {f : Space → Space} (h : Relative W (J.pressure r) r M f) :
    ∃ S : MatrixField, Correction J r M S ∧ Solves S f ∧ (∀ x ∉ W, S x = 0) ∧
      ∀ x e : Space, ‖S x e‖ ≤ M*r*J.pressure r x*‖e‖ ∧
        (‖e‖ ≤ 1 → ‖fderiv ℝ (fun y => S y e) x‖ ≤ M) := by
  obtain ⟨S,a,b,t⟩ := h
  have l (x e : Space) := all_vectors (S:=S x) (fun y z => (t x y z).1) e
  refine ⟨S,⟨a.smooth,a.symmetric,?_⟩,a,b,fun x e => ⟨l x e,fun k => (t x e k).2⟩⟩
  intro x e
  rw [sq,← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (l x e) (norm_nonneg e))

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
