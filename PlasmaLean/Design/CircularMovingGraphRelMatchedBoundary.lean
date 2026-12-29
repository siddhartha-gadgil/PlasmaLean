/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedFlat

/-! # Quadratic control of a flat factor times a possibly singular coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Edge

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Set E} {f : E → F} {g : E → G}

variable [FiniteDimensional ℝ E]

theorem Flat.cost (o : Region Ω) (a : Flat Ω f) (b : Growth Ω g)
    (B : F →L[ℝ] G →L[ℝ] H) {x : E} (h : x ∉ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖B (f y) (g y)‖ ≤ C * ‖y-x‖^2 := by
  obtain ⟨n,A,p,j⟩ := b x h
  obtain ⟨L,q,w⟩ := a.power o x (n+2)
  refine ⟨‖B‖ * L * A,by positivity,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp j,ball_mem_nhds x
    (by norm_num : (0:ℝ) < 1/2)] with y hy hyx
  by_cases m : y ∈ Ω
  · obtain ⟨z,hz,d⟩ := o.op.isClosed_compl.exists_infDist_eq_dist ⟨x,h⟩ y
    have r : dist y z ≤ dist y x := d.ge.trans (infDist_le_dist_of_mem h)
    have k : dist y x < 1/2 := mem_ball.mp hyx
    have v : z ∈ closedBall x 1 := mem_closedBall.mpr
      ((dist_triangle z y x).trans (by rw [dist_comm z y]; linarith))
    have u := w y (mem_closedBall.mpr (by linarith)) z v hz
    rw [dist_eq_norm] at d
    rw [dist_eq_norm,dist_eq_norm] at r
    have i := hy m
    rw [d] at i
    calc
      _ ≤ ‖B‖ * (L * ‖y-z‖^(n+2)) * ‖g y‖ :=
        (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left u (norm_nonneg B)) (norm_nonneg _))
      _ = ‖B‖ * L * (‖g y‖ * ‖y-z‖^n) * ‖y-z‖^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left i (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) r 2) (sq_nonneg _) (by positivity)
  simp [a.zero y m]
  positivity

theorem Flat.contact (o : Region Ω) (a : Flat Ω f) (b : Growth Ω g)
    (B : F →L[ℝ] G →L[ℝ] H) {x : E} (h : x ∉ Ω) :
    HasFDerivAt (fun y => B (f y) (g y)) (0 : E →L[ℝ] H) x := by
  obtain ⟨C,_,k⟩ := a.cost o b B h
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c p
  have t : ∀ᶠ y in 𝓝 x, C * ‖y-x‖ < c := by
    have w : Continuous (fun y => C * ‖y-x‖) := by fun_prop
    exact w.continuousAt.eventually (gt_mem_nhds (by simpa using p))
  filter_upwards [k,t] with y hy m
  simp [a.zero x h]
  rw [sq,← mul_assoc] at hy
  exact hy.trans (mul_le_mul_of_nonneg_right m.le (norm_nonneg _))

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
