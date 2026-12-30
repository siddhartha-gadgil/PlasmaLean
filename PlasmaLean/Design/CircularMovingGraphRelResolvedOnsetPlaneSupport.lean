/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneGradient

/-! # Small positive gas fractions on the far side of a supporting plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}


theorem support_plane (w : ℝ) (p : 0 < w) (O : Set Space) (o : IsOpen O)
    (n : O.Nonempty) (b : Bornology.IsBounded O) (η : ℝ) (q : 0 < η)
    (e : Space) (u : ‖e‖ = 1) :
    ∃ D, (∃ x, D < ⟪x,e⟫ ∧ 0 < fraction w O x) ∧
      ∀ x, D ≤ ⟪x,e⟫ → fraction w O x < η ∧
        ‖fderiv ℝ (fraction w O) x‖ ≤ -2 * (fderiv ℝ (fraction w O) x e) := by
  obtain ⟨z,m,f⟩ := b.isCompact_closure.exists_isMaxOn n.closure
    (show ContinuousOn (fun y => ⟪y,e⟫) (closure O) by fun_prop)
  obtain ⟨s,a,j⟩ := thin_cap q
  refine ⟨⟪z,e⟫+w*(1-s),?_,?_⟩
  · refine ⟨z+(w*(1-s/2)) • e,?_,positive_near p o m ?_⟩
    · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,u]
      nlinarith only [mul_pos p a.1]
    · have r : 0 < 1-s/2 := by linarith only [a.2]
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (mul_pos p r).le,u]
      nlinarith only [mul_pos p a.1]
  intro x hx
  have g (y : Space) (hy : y ∈ O) : w*(1-s) ≤ ⟪x-y,e⟫ := by
    have l : ⟪y,e⟫ ≤ ⟪z,e⟫ := f (subset_closure hy)
    rw [inner_sub_left]
    linarith only [hx,l]
  refine ⟨(mass_upper p (s:=s) ⟨a.1,by linarith only [a.2]⟩ o.measurableSet ?_).trans_lt j,
    plane_gradient p o b ?_⟩
  · intro y hy
    exact (g y hy).trans ((real_inner_le_norm ..).trans_eq (by rw [u,mul_one]))
  intro y hy
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left a.2 p.le] : w/2 ≤ w*(1-s)) (g y hy)

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
