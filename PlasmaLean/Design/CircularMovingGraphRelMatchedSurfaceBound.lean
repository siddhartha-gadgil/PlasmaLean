/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSurfaceProbe

/-! # Bounding flux and identifying a positive direction on every small cap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank
namespace Mollifier
variable {O : Set Space} {x y n : Space} {d : Space → ℝ} {R K : ℝ}
  {b : Surface O}
variable {r : ℝ}

theorem Level.probe_bound (g : Level b d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x n : Space, ‖n‖ = 1 → ∀ r > 0,
      ∫ y, ⟪gradient d y,n⟫ * probe x r y ∂areaMeasure b ≤ C * r^2 := by
  obtain ⟨C,c,h⟩ := probe_deriv
  have v : 0 < volume.real (ball (0:Space) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨4*C*volume.real (ball (0:Space) 1),by positivity,?_⟩
  intro x n k r p
  apply (le_abs_self _).trans
  rw [← abs_neg,← g.gauss (probe_smooth x r) n]
  let f (y : Space) := fderiv ℝ (probe x r) y n
  have i : volume.restrict O (closedBall x (2*r)) ≤ volume (closedBall x (2*r)) :=
    Measure.restrict_le_self _
  have t := norm_setIntegral_le_of_norm_le_const (f:=f)
    (i.trans_lt measure_closedBall_lt_top) (fun y _ => h x y n k r p)
  have e : ∀ y ∉ closedBall x (2*r), f y = 0 :=
    fun y hy => by simp [f,probe_zero_deriv p hy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero e,Real.norm_eq_abs] at t
  apply t.trans
  apply (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono measure_closedBall_lt_top.ne i)
    (show 0 ≤ C / (2*r) by positivity)).trans
  change C / (2*r) * volume.real (closedBall x (2*r)) ≤ _
  rw [volume.addHaar_real_closedBall x (show 0 ≤ 2*r by positivity),dimension]
  apply le_of_eq
  field_simp
  ring

theorem Level.aligned (g : Level b d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ≤ ε, ∀ x : Space, (closedBall x r ∩ frontier O).Nonempty →
      ∃ n : Space, ‖n‖ = 1 ∧ ∀ y ∈ frontier O, y ∈ closedBall x (2*r) →
        1/2 ≤ ⟪gradient d y,n⟫ := by
  have c : ContDiff ℝ 1 (fderiv ℝ d) := g.smooth.fderiv_right (by norm_num)
  obtain ⟨C,p,l⟩ := bounded_slope c (g.compact.fderiv ℝ)
  refine ⟨1/(6*C),by positivity,?_⟩
  rintro r e x ⟨z,m,t⟩
  rw [g.front] at t
  obtain ⟨q,rfl⟩ := t
  refine ⟨b.n q,b.unit _,?_⟩
  intro y _ h
  have u := (fderiv ℝ d (b.F q) - fderiv ℝ d y).le_opNorm (b.n q)
  have a : ‖fderiv ℝ d (b.F q) - fderiv ℝ d y‖ ≤ 1/2 := by
    apply (l _ _).trans
    rw [← dist_eq_norm]
    have b₁ := (dist_triangle_right (b.F q) y x).trans
      (add_le_add (mem_closedBall.mp m) (mem_closedBall.mp h))
    nlinarith only [mul_le_mul_of_nonneg_left b₁ p.le, (le_div_iff₀ (by positivity)).mp e]
  rw [b.unit,mul_one] at u
  have v := u.trans a
  change ‖fderiv ℝ d (b.F q) (b.n q) - fderiv ℝ d y (b.n q)‖ ≤ 1/2 at v
  rw [← inner_gradient_left,← inner_gradient_left,g.normal,
    real_inner_self_eq_norm_sq,b.unit,one_pow,Real.norm_eq_abs] at v
  linarith [(abs_le.mp v).2]

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
