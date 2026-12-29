/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardPath

/-! # Lower bounds for changes along a line from a point in the layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank InnerProductSpace
open scoped Classical
namespace Mollifier.Inward
variable {O W : Set Space} {b : Surface O} {d : Space → ℝ}
variable {r h K M q t s : ℝ} {a x y z v : Space}
open Ray (times time_pos)
variable {D : Space → ℝ}


def rate (D : Space → ℝ) (q : ℝ) (z v : Space) (s : ℝ) :=
  fderiv ℝ D (Ray.base s z v) (speed q s z v)

theorem speed_continuous (q : ℝ) (z v : Space) :
    ContinuousOn (fun s => speed q s z v) times := by
  have f : ContinuousOn (fun s : ℝ => q/s^2) times :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun _ i => pow_ne_zero _ (time_pos i).ne')
  exact f.smul continuousOn_const

theorem rate_continuous (c : ContDiff ℝ 1 D) (q : ℝ) (z v : Space) :
    ContinuousOn (rate D q z v) times :=
  ((c.continuous_fderiv one_ne_zero).comp_continuousOn
    (base_continuous z v)).clm_apply (speed_continuous q z v)

theorem path_change (c : ContDiff ℝ 1 D) (i : q ∈ times) (j : s ∈ Icc q 1) (z v : Space) :
    ∫ u in Icc q s, rate D q z v u = D (Ray.base s z v)-D (Ray.base q z v) := by
  have a : uIcc q s ⊆ times := by
    rw [uIcc_of_le j.1]
    exact Icc_subset_Icc i.1 j.2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le j.1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => D (Ray.base t z v)) ?_
    (((rate_continuous c q z v).mono a).intervalIntegrable)
  intro t ht
  exact (c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    (base_derivative i (time_pos (a ht)) z v)

variable (g : Geometry b d W h K) (ma : a ∈ frontier O) (mv : v ∈ pad d h a)
  (i : q ∈ times) (my : Ray.base q z v ∈ ball a (h/8)) (j : s ∈ Icc q 1)
include g ma mv i my j

theorem level_rate : h/4 ≤ rate d q z v s := by
  rw [rate,← inner_gradient_left]
  exact transverse g ma mv i my j (by simpa using g.pos.le)

theorem fraction_rate (p : r ∈ Ioc (0:ℝ) (h/4)) :
    h/4 * mass r (areaMeasure b) (Ray.base s z v) ≤ rate (fraction r O) q z v s := by
  let w := Ray.base s z v
  let V := speed q s z v
  have c := Residual.weighed (μ:=areaMeasure b) p.1 g.level.normal_continuous w
  have t : Integrable (fun y => ⟪V,density r (w-y) • gradient d y⟫) (areaMeasure b) :=
    c.const_inner V
  rw [rate,← inner_gradient_left,Residual.gradient_fraction g.level p.1,
    sheetCurrent,real_inner_comm,← integral_inner c,mass,average,← integral_const_mul]
  apply integral_mono ((integrable_shift (smooth r).continuous (compact p.1) w).const_mul _) t
  intro y
  dsimp only
  rw [real_inner_smul_right,mul_comm (h/4),real_inner_comm]
  rcases lt_or_ge ‖w-y‖ r with u|u
  · have m : ‖y-w‖ ≤ h := by rw [norm_sub_rev]; linarith [p.2,g.pos]
    exact mul_le_mul_of_nonneg_left (transverse g ma mv i my j m) (nonneg p.1 _)
  simp only [zero p.1 u,zero_mul,le_refl]

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
