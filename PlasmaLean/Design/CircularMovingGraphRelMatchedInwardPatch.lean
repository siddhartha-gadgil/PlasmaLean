/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInwardGeometry

/-! # Quantitative transversality in each surface patch -/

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
variable (g : Geometry b d W h K)


def pad (d : Space → ℝ) (h : ℝ) (a : Space) := ball (center d h a) (h/8)

namespace Geometry
include g

theorem unit (ma : a ∈ frontier O) : ‖gradient d a‖ = 1 := by
  rw [g.level.front] at ma
  obtain ⟨z,rfl⟩ := ma
  rw [g.level.normal,b.unit]

theorem axis (ma : a ∈ frontier O) : ‖center d h a - a‖ = h := by
  rw [center,add_sub_cancel_left,norm_smul,g.unit ma,Real.norm_of_nonneg g.pos.le,mul_one]

theorem near (ma : a ∈ frontier O) (mv : v ∈ pad d h a) : v ∈ ball a (2*h) := by
  have j : dist (center d h a) a = h := by rw [dist_eq_norm,g.axis ma]
  apply mem_ball.mpr
  linarith only [dist_triangle v (center d h a) a,mem_ball.mp mv,j,g.pos]

theorem patch (ma : a ∈ frontier O) :
    ball a (2*h) ⊆ W := by
  intro z hz
  exact g.outer (mem_cthickening_of_dist_le z a _ _ ma
    (by linarith [g.pos,mem_ball.mp hz]))

theorem alignment (ma : a ∈ frontier O) (mv : v ∈ pad d h a) (my : y ∈ ball a (h/8))
    (mx : ‖x-a‖ ≤ 3*h) : h/2 ≤ ⟪gradient d x,v-y⟫ := by
  let n := gradient d a
  let e := v-y-h • n
  have eq : e = (v-center d h a) - (y-a) := by unfold e n center; abel
  have u : ‖e‖ ≤ h/4 := by
    rw [eq]
    apply (norm_sub_le _ _).trans
    rw [← dist_eq_norm,← dist_eq_norm]
    linarith only [mem_ball.mp mv,mem_ball.mp my]
  have w : v-y = h • n + e := by unfold e; abel
  have t : ‖n‖ = 1 := g.unit ma
  have i : ‖v-y‖ ≤ 2*h := by
    rw [w]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg g.pos.le,t]
    linarith [g.pos]
  have j := (abs_le.mp (abs_real_inner_le_norm n e)).1
  rw [t] at j
  have q : 3*h/4 ≤ ⟪n,v-y⟫ := by
    rw [w,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,t]
    linarith
  have f := (abs_le.mp ((abs_real_inner_le_norm (gradient d x - n) (v-y)).trans
    (mul_le_mul (g.normal a x mx) i (norm_nonneg _) (by norm_num)))).1
  rw [inner_sub_left] at f
  linarith

theorem full (ma : a ∈ frontier O) (mv : v ∈ pad d h a) (my : y ∈ ball a (h/8))
    (t₀ : t ∈ Icc (1/2:ℝ) 1) (p : r ∈ Ioc (0:ℝ) (h/4)) :
    fraction r O (t • v+(1-t) • y) = 1 := by
  have d0 : dist y (center d h a) < h/8+h := by
    have j : dist a (center d h a) = h := by rw [dist_comm,dist_eq_norm,g.axis ma]
    linarith only [dist_triangle y a (center d h a),j,mem_ball.mp my]
  have i : dist (t • v+(1-t) • y) (center d h a) ≤ 5*h/8 := by
    rw [dist_eq_norm,show t • v+(1-t) • y - center d h a =
        t • (v-center d h a)+(1-t) • (y-center d h a) by module]
    apply (norm_add_le _ _).trans
    have a₁ : 0 ≤ t := by linarith [t₀.1]
    have a₂ := sub_nonneg.mpr t₀.2
    rw [norm_smul,norm_smul,Real.norm_of_nonneg a₁,Real.norm_of_nonneg a₂,
      ← dist_eq_norm,← dist_eq_norm]
    nlinarith only [mul_le_mul_of_nonneg_left (mem_ball.mp mv).le a₁,
      mul_le_mul_of_nonneg_left d0.le a₂,mul_le_mul_of_nonneg_right t₀.1 g.pos.le]
  apply fraction_inside p.1
  intro x hx
  apply g.inward a ma
  apply mem_ball.mpr
  linarith only [mem_ball.mp hx,p.2,i,g.pos,dist_triangle x (t • v+(1-t) • y) (center d h a)]

end Geometry

end Mollifier.Inward

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
