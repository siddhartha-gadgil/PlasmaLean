/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMetricFibre
public import PlasmaLean.Design.CircularMetricEnergy


/-! # A uniform discriminant margin for displaced real states -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

namespace MetricData

private theorem quotient_error {x y : ℂ} {a R B : ℝ} (r : R < 1/2)
    (den : ‖y-1‖ ≤ R) (num : ‖x-(a:ℂ)‖ ≤ R) (bd : |a| ≤ B) :
    |(x/y).re - a| ≤ 2*(1+B)*R := by
  have h := norm_sub_norm_le (1:ℂ) y
  rw [norm_one,norm_sub_rev] at h
  have low : 1/2 ≤ ‖y‖ := by linarith
  have nz : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have n : ‖(a:ℂ)‖ ≤ B := by simpa using bd
  have bn := (norm_nonneg _).trans n
  have e : x/y - (a:ℂ) = (x-a-(a:ℂ)*(y-1))/y := by field_simp; ring
  have d := Complex.abs_re_le_norm (x/y-(a:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re,e,norm_div] at d
  refine d.trans ((div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) low).trans ?_)
  have t := norm_sub_le (x-a) ((a:ℂ)*(y-1))
  rw [norm_mul] at t
  linarith [mul_le_mul n den (norm_nonneg _) bn]

theorem margin (g : MetricData) (p : Label) {δ B : ℝ} (pd : 0 < δ)
    (bd : ∀ z, |p z| ≤ B) (seed : ∀ z, δ^2 ≤ g.disc 0 z (p z)) (hc : ∀ z, 0 < g.c z)
    (uc : UniformContinuousOn (Function.uncurry (g.disc 0)) {w : Phase | |w.2| ≤ B+1}) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 ≤ t → ∀ (z : ℝ × ℝ) (v : State5),
      |v.1.re-z.1| ≤ R → ‖v.2.2.1-1‖ ≤ R → ‖v.2.2.2.2-(p z : ℂ)‖ ≤ R →
      ((v.1.re,z.2),(Setup.momentum v).re) ∈ g.safe t (δ/2) := by
  have bn := (abs_nonneg _).trans (bd 0)
  obtain ⟨ε,pe,h⟩ := Metric.uniformContinuousOn_iff.mp uc (δ^2/2) (by positivity)
  obtain ⟨R,pr,small⟩ := exists_between (show 0 < min (min (1/2) ε)
    (min 1 ε / (2*(1+B))) by positivity)
  simp only [lt_min_iff] at small
  refine ⟨R,pr,?_⟩
  intro t ht z v hx hj hw
  let w := (v.1.re,z.2)
  let y := (Setup.momentum v).re
  have q : |y - p z| < min 1 ε :=
    (quotient_error small.1.1 hj hw (bd z)).trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity : 0 < 2*(1+B))).mp small.2)
  have by' : |y| ≤ B+1 := by
    linarith [abs_sub_abs_le_abs_sub y (p z),bd z,(lt_min_iff.mp q).1]
  have near : dist (w,y) (z,p z) < ε := by
    simp only [Prod.dist_eq,w,dist_self,Real.dist_eq,max_lt_iff]
    exact ⟨⟨hx.trans_lt small.1.2,pe⟩,(lt_min_iff.mp q).2⟩
  have c := h (w,y) by' (z,p z) (show |p z| ≤ B+1 by linarith [bd z]) near
  rw [Real.dist_eq] at c
  change |g.disc 0 w y - g.disc 0 z (p z)| < δ^2/2 at c
  have mono : g.disc 0 w y ≤ g.disc t w y := by
    unfold disc level
    linarith [mul_nonneg (hc w).le ht]
  change (δ/2)^2 ≤ g.disc t w y
  nlinarith [seed z,(abs_lt.mp c).1]

end MetricData

end PlasmaLean.Circular.CoilControl.Newton
