/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceDifferences
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceScalar

/-! # One reference constant for the traces and their squared jump -/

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
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F G : Space → E} {y z : Space} {K : ℝ}


structure Control (a : Face b d g A B p) (K : ℝ) : Prop where
  pos : 0 < K
  left : ∀ u v, ‖A v-A u‖ ≤ K * ‖v-u‖
  right : ∀ u v, ‖B v-B u‖ ≤ K * ‖v-u‖
  gap : ∀ u v, ‖g v-g u‖ ≤ K * ‖v-u‖
  derivative : ∀ x, ‖gradient g x‖ ≤ K
  current : ∀ y ∈ frontier O, ‖jump d A B y‖ ≤ K

theorem Face.control (a : Face b d g A B p) : ∃ K, Control a K := by
  obtain ⟨U,u,f⟩ := bounded_slope a.left a.kl
  obtain ⟨V,v,j⟩ := bounded_slope a.right a.kr
  obtain ⟨W,w,l⟩ := a.squared.lipschitz
  obtain ⟨D,n,k⟩ := gradient_bound a.squared
  have c : IsCompact (frontier O) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_frontier,b.regular.bd.closure.subset frontier_subset_closure⟩
  obtain ⟨J,t⟩ := c.exists_bound_of_continuousOn (jump_continuous a.level
    a.left.continuous a.right.continuous).continuousOn
  refine ⟨U+V+W+D+|J|,?_⟩
  constructor
  · positivity
  · exact fun y z => (f y z).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg J]) (norm_nonneg _))
  · exact fun y z => (j y z).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg J]) (norm_nonneg _))
  · exact fun y z => (l y z).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg J]) (norm_nonneg _))
  · exact fun x => (k x).trans (by linarith [abs_nonneg J])
  exact fun y hy => (t y hy).trans (by linarith [le_abs_self J])

variable {a : Face b d g A B p}

theorem Control.discrepancy_gain (c : Control a K) (h : 0 < r) (e : ‖x-y‖ ≤ 2*r) :
    ‖discrepancy O A B r x y‖ ≤ 4*K*r ∧
      ∀ z, ‖x-z‖ ≤ r → ‖discrepancy O A B r x y-discrepancy O A B r z y‖ ≤
        4*K*kernelL1*‖x-z‖ :=
  error_gain (P:=fun w => discrepancy O A B r w y) a.integrable.locallyIntegrable
    b.regular.op.measurableSet c.left c.right c.pos.le h (fun _ => rfl) e

theorem half_minus (h : 0 < r) (O : Set Space) (x : Space) :
    ‖1/2-fraction r O x‖ ≤ 1 := by
  obtain ⟨i,j⟩ := range h O x
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

def coefficient (K : ℝ) := 4*K*(1+K)
def variation (K : ℝ) := 4*K*kernelL1*(2+K)

theorem coefficient_pos (k : 0 < K) : 0 < coefficient K := by unfold coefficient; positivity
theorem variation_pos (k : 0 < K) : 0 < variation K := by
  have a := l1_pos
  unfold variation
  positivity

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
