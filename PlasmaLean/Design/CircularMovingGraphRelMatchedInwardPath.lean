/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardCommon

/-! # Derivatives and transversality of the expanding line integral -/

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

def speed (q s : ℝ) (z v : Space) := (q/s^2) • (v-Ray.base q z v)

theorem base_line (i : q ∈ times) (j : 0 < s) (z v : Space) :
    Ray.base s z v = (q/s) • Ray.base q z v + (1-q/s) • v := by
  apply smul_right_injective Space j.ne'
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ j.ne',mul_sub,mul_one,
    mul_div_cancel₀ _ j.ne']
  have a := Ray.base_eq j.ne' z v
  have b := Ray.base_eq (time_pos i).ne' z v
  calc
    _ = z-(1-s) • v := (eq_sub_iff_add_eq.mpr a)
    _ = _ := by nth_rw 1 [← b]; module

theorem base_derivative (i : q ∈ times) (j : 0 < s) (z v : Space) :
    HasDerivAt (fun t => Ray.base t z v) (speed q s z v) s := by
  have l := (((hasDerivAt_id' s).inv j.ne').const_mul q)
  have e := (l.smul_const (Ray.base q z v)).add ((l.const_sub 1).smul_const v)
  have k : (q*(-1/s^2)) • Ray.base q z v + -(q*(-1/s^2)) • v = speed q s z v := by
    unfold speed
    module
  rw [k] at e
  apply e.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds j] with t ht
  simpa only [Pi.inv_apply,Pi.add_apply,div_eq_mul_inv] using base_line i ht z v

theorem base_continuous (z v : Space) : ContinuousOn (fun t => Ray.base t z v) times :=
  fun _ i => (base_derivative i (time_pos i) z v).continuousAt.continuousWithinAt

theorem later (i : q ∈ times) (j : s ∈ Icc q 1) : s ∈ times := ⟨i.1.trans j.1,j.2⟩

variable (g : Geometry b d W h K) (ma : a ∈ frontier O) (mv : v ∈ pad d h a)
  (i : q ∈ times) (my : Ray.base q z v ∈ ball a (h/8)) (j : s ∈ Icc q 1)

include g ma mv my i j
theorem at_later : Ray.base s z v ∈ ball a (2*h) := by
  have t := time_pos (later i j)
  rw [base_line i t]
  have u : 0 ≤ 1-q/s := sub_nonneg.mpr ((div_le_one t).mpr j.1)
  exact convex_ball a (2*h) (ball_subset_ball (by linarith [g.pos]) my) (g.near ma mv)
    (div_nonneg (time_pos i).le t.le) u (add_sub_cancel _ _)

theorem transverse (m : ‖x-Ray.base s z v‖ ≤ h) :
    h/4 ≤ ⟪gradient d x,speed q s z v⟫ := by
  have b₀ := mem_ball.mp (at_later g ma mv i my j)
  have u : ‖x-a‖ ≤ 3*h := by
    rw [← dist_eq_norm] at m ⊢
    linarith only [b₀,m,dist_triangle x (Ray.base s z v) a]
  have f := g.alignment ma mv my u
  have e := time_pos (later i j)
  have l : 1/2 ≤ q/s^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [i.1,j.2,e]
  rw [speed,real_inner_smul_right]
  exact le_trans (by linarith : h/4 ≤ (1/2)*(h/2))
    (mul_le_mul l f (half_pos g.pos).le (by positivity))

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
