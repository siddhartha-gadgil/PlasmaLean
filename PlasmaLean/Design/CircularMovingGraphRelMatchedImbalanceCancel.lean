/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceFace

/-! # Exact cancellation at every integration point -/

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


def discrepancy (O : Set Space) (A B : Space → Space) (r : ℝ) (x y : Space) :=
  smoothField r (O.piecewise A B) x - (B y + fraction r O x • (A y-B y))

def mismatch (O : Set Space) (d g : Space → ℝ) (A B : Space → Space)
    (r : ℝ) (x y : Space) :=
  ((1/2-fraction r O x)*(scalar r g x-g y)) • gradient d y -
    cross (jump d A B y) (discrepancy O A B r x y)

def tailForce (O : Set Space) (g : Space → ℝ) (r : ℝ) (x : Space) :=
  (fraction r O x * (1-fraction r O x)/2) • gradient (scalar r g) x

theorem sheets_linear [IsFiniteMeasure μ] (a : Continuous A) (b : Continuous B)
    (h : 0 < r) (x Z : Space) (t : ℝ) :
    t • sheetCurrent r μ A x - cross (sheetCurrent r μ B x) Z =
      ∫ y, density r (x-y) • (t • A y - cross (B y) Z) ∂μ := by
  let C := crossBilinear.flip Z
  have i := weighed (μ:=μ) h a x
  have j := weighed (μ:=μ) h b x
  change t • (∫ y, density r (x-y) • A y ∂μ) -
    C (∫ y, density r (x-y) • B y ∂μ) = _
  rw [← integral_smul,← C.integral_comp_comm j]
  erw [← integral_sub (i.smul t) (C.integrable_comp j)]
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.smul_apply,smul_comm t,map_smul,smul_sub]
  rfl

theorem Face.integrated (a : Face b d g A B p) (h : 0 < r) (x : Space) :
    force b d g A B p r x =
      (∫ y, density r (x-y) • mismatch O d g A B r x y ∂areaMeasure b) +
        tailForce O g r x := by
  rw [force,term_gradient a.level h a.squared,add_sub_right_comm,
    sheets_linear a.level.normal_continuous
      (jump_continuous a.level a.left.continuous a.right.continuous) h]
  refine congrArg (· + tailForce O g r x) (integral_congr_ae ?_)
  filter_upwards [a.level.support] with y hy
  unfold mismatch discrepancy jump
  rw [a.exact y hy,(a.balance y hy).remainder]

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
