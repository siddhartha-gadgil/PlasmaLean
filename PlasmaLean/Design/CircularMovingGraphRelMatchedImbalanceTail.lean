/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceScale

/-! # The pressure remainder keeps the vanishing volume fraction -/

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


theorem parabola {s : ℝ} (j : s ∈ Icc (0:ℝ) 1) :
    ‖s*(1-s)/2‖ ≤ s := by
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [j.1,j.2]

theorem parabola_delta {s t : ℝ} (i : s ∈ Icc (0:ℝ) 1) (j : t ∈ Icc (0:ℝ) 1) :
    ‖s*(1-s)/2-t*(1-t)/2‖ ≤ ‖s-t‖ := by
  rw [show s*(1-s)/2-t*(1-t)/2 = (s-t)*((1-s-t)/2) by ring,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [i.1,i.2,j.1,j.2]

namespace Control
variable (c : Control a K) (h : 0 < r)
include c h

theorem tail_value (x : Space) :
    ‖tailForce O g r x‖ ≤ K * fraction r O x := by
  rw [tailForce,norm_smul,mul_comm K]
  exact mul_le_mul (parabola (range h O x)) (scalar_slopes a.squared h c.derivative x).1
    (norm_nonneg _) (range h O x).1

theorem tail_delta (e : ‖x-z‖ ≤ r) :
    ‖tailForce O g r x-tailForce O g r z‖ ≤ (2*K*kernelL1)/r * ‖x-z‖ := by
  obtain ⟨j,i⟩ := scalar_slopes a.squared h c.derivative x
  have t := fraction_delta b.regular.op.measurableSet h e
  have v := (parabola_delta (range h O x) (range h O z)).trans t
  have eq (s t : ℝ) (X Y : Space) : s • X-t • Y = (s-t) • X+t • (X-Y) := by module
  unfold tailForce
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add
    (mul_le_mul v j (norm_nonneg _) ((norm_nonneg _).trans v))
    (mul_le_mul ((parabola (range h O z)).trans (range h O z).2) (i z e)
      (norm_nonneg _) zero_le_one)).trans_eq (by ring)

end Control

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
