/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceScale

/-! # The force integrand gains one power of the smoothing radius -/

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
variable {a : Face b d g A B p}


namespace Control
variable (c : Control a K) (h : 0 < r) (m : y ∈ frontier O) (e : ‖x-y‖ ≤ 2*r)
include c h m e

theorem value : ‖mismatch O d g A B r x y‖ ≤ coefficient K * r := by
  have j := (scalar_gain a.squared c.gap c.pos.le h e).1
  have i := (c.discrepancy_gain h e).1
  unfold mismatch coefficient
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,(a.balance y m).unit,mul_one,norm_mul]
  refine (add_le_add
    (mul_le_mul (half_minus h _ _) j (norm_nonneg _) zero_le_one)
    ((norm_cross_le _ _).trans (mul_le_mul (c.current y m) i (norm_nonneg _) c.pos.le))).trans_eq ?_
  ring

omit m in
theorem scalar_change (z : Space) (q : ‖x-z‖ ≤ r) :
    ‖(1/2-fraction r O x)*(scalar r g x-g y) -
        (1/2-fraction r O z)*(scalar r g z-g y)‖ ≤ 8*K*kernelL1*‖x-z‖ := by
  obtain ⟨j,i⟩ := scalar_gain a.squared c.gap c.pos.le h e
  have t := fraction_delta b.regular.op.measurableSet h q
  have eq (u v s t : ℝ) : (1/2-u)*s - (1/2-v)*t = (v-u)*s+(1/2-v)*(s-t) := by ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_sub_rev (fraction r O z)]
  refine (add_le_add
    (mul_le_mul t j (norm_nonneg _) ((norm_nonneg _).trans t))
    (mul_le_mul (half_minus h _ _) (i z q) (norm_nonneg _) zero_le_one)).trans_eq ?_
  field_simp
  ring

theorem delta (z : Space) (q : ‖x-z‖ ≤ r) :
    ‖mismatch O d g A B r x y-mismatch O d g A B r z y‖ ≤ variation K * ‖x-z‖ := by
  have i := (c.discrepancy_gain h e).2 z q
  unfold mismatch variation
  rw [sub_sub_sub_comm,← sub_smul,← crossBilinear_apply,← crossBilinear_apply,
    ← map_sub,crossBilinear_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,(a.balance y m).unit,mul_one]
  exact (add_le_add (c.scalar_change h e z q)
    ((norm_cross_le _ _).trans
      (mul_le_mul (c.current y m) i (norm_nonneg _) c.pos.le))).trans_eq (by ring)

end Control

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
