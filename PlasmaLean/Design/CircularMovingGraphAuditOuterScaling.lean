/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingLarge
public import PlasmaLean.Design.CircularMovingGraphAuditWindingFirst

/-! # Physical pressure scales and the joint window for both slope variables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy


variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {c : ℝ} {f : ℝ → ℝ} {r : ℝ}

theorem scaling_window {μ P Q K ε : ℝ} (pm : 0 < μ) (pq : Q < P) (q : 0 < Q)
    (k : 0 < K) (pe : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u t x y : ℝ,
      0 < u → 0 < t → L^2 * u^3 = μ*(P-Q) → L^2 * t = μ*P →
      |x-ι| < 2*u^2 → |y-ι| ≤ K*t →
      u^3 ∈ Ioo (0:ℝ) ε ∧ |x-ι| < ε ∧ |y-ι| < ε ∧
      (t-u^3) ∈ Ioc (0:ℝ) 1 ∧ √(t-u^3) < ε ∧ |x-y| < √(t-u^3) := by
  have pp := q.trans pq
  have a := sub_pos.mpr pq
  let b := min (1:ℝ) (min ((P-Q)/(K*P)) (Q/(9*(P-Q))))
  have pb : 0 < b := by unfold b; positivity
  obtain ⟨n,h⟩ := pressure_small (show 0 < min (b^2) ε from by positivity) 2 K
    (μ*(P-Q)) (μ*P)
  obtain ⟨m,g⟩ := pressure_small (show 0 < min (1:ℝ) (ε^2) from by positivity) 2 1
    (μ*(P-Q)) (μ*P)
  filter_upwards [eventually_gt_atTop n,eventually_gt_atTop m,eventually_gt_atTop (0:ℝ)]
    with L hn hm hl
  intro u t x y pu pt hx hy cx cy
  obtain ⟨u₂,t₁⟩ := h L u t hn pu pt hx hy
  have t₂ := (g L u t hm pu pt hx hy).2
  rw [lt_min_iff] at u₂ t₁ t₂
  have ub : u < b := by nlinarith [sq_nonneg (u-b)]
  simp only [b,lt_min_iff] at ub
  have uy := (lt_div_iff₀ (by positivity : 0 < K*P)).mp ub.2.1
  have ux := (lt_div_iff₀ (by positivity : 0 < 9*(P-Q))).mp ub.2.2
  have e : (t-u^3)*L^2 = μ*Q := by linear_combination hy-hx
  have P₁ : K*t < u^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ L^2 * u from by positivity)
    linear_combination μ * uy + K*u * hy - hx
  have P₂ : 0 < t-u^3 := pos_of_mul_pos_left (e.symm ▸ (show 0 < μ*Q by positivity))
    (sq_nonneg L)
  have P₃ : 3*u^2 < √(t-u^3) := by
    rw [lt_sqrt (by positivity)]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg L)
    linear_combination μ*ux + 9*u*hx - e
  refine ⟨⟨by positivity,?_⟩,cx.trans (by linarith),cy.trans_lt (by linarith),
    ⟨P₂,by linarith [pow_pos pu 3]⟩,?_,?_⟩
  · nlinarith [mul_lt_mul_of_pos_right ub.1 (sq_pos_of_pos pu)]
  · exact (sqrt_lt P₂.le pe.le).mpr (by linarith [pow_pos pu 3])
  · exact lt_trans ((abs_sub_le x ι y).trans_lt (by rw [abs_sub_comm ι y]; linarith)) P₃

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
