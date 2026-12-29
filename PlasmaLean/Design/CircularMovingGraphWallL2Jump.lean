/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Field

/-! # Lower bound for the normal pressure term on a moved interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B : Map3} {δ ε l m : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

variable {K N : Map3} {n : ℝ} {f : Label}

theorem jump_bound (x : FaceField K X) (y : FaceField K Y)
    (ck : ContDiff ℝ 2 K) (imm : ∀ q, Function.Injective (fderiv ℝ K q))
    (cn : Continuous N) (un : ∀ q, ‖N q‖ = 1)
    (pm : 0 < m) (pn : 0 < n)
    (hx : TraceCurvature i K (X ∘ K) m) (hy : TraceCurvature i K (Y ∘ K) n)
    (f : Label) (cf : Continuous f) :
    -((m+n) * weightedRow i f f) ≤ Load.potential (normalJump K N X Y) f := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cj := jump_continuous x y ck imm cn
  rw [weightedRow,Load.potential,← neg_mul,← integral_const_mul]
  apply integral_mono_ae (cell_integrable (continuous_const.mul ((ca.mul cf).mul cf)))
    (cell_integrable (cj.mul (cf.pow 2)))
  filter_upwards [ae_cell] with q hq
  have dk := ck.differentiable (by norm_num) q
  have a := (abs_le.mp (hx.bound pm hq dk (x.deriv q) (x.curl q) (x.tangent q) _ (un q))).1
  have b := (abs_le.mp (hy.bound pn hq dk (y.deriv q) (y.curl q) (y.tangent q) _ (un q))).2
  change -(m+n) * (i.area q * f q * f q) ≤ normalJump K N X Y q * f q ^ 2
  rw [jump_eq x y N q]
  exact le_trans (le_of_eq (by ring : -(m+n) * (i.area q * f q * f q) =
    (-(m * i.area q) - n * i.area q) * f q ^ 2))
    (mul_le_mul_of_nonneg_right (by rw [mul_sub]; exact sub_le_sub a b) (sq_nonneg _))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
