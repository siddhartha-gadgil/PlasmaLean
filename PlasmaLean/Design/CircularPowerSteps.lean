/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareExistence


/-! # Summable changes of the complex labels and derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

def ComplexSteps (s : ℝ) (f : ℕ → Angular) : Prop :=
  ∃ u : ℕ → ℝ, Summable u ∧ (∀ n, ∀ z ∈ strip s, DifferentiableAt ℂ (f n) z) ∧
    (∀ z ∈ strip s, ∃ C : ℝ, ∀ n, dist (f n z) (f (n+1) z) ≤ C*u n) ∧
    (∀ n, ∀ z ∈ strip s, dist (fderiv ℂ (f n) z) (fderiv ℂ (f (n+1)) z) ≤ u n)

theorem complex_axes_bound {D : Angles →L[ℂ] ℂ} {δ : ℝ}
    (a : ‖D (1,0)‖ ≤ δ) (u : ‖D (0,1)‖ ≤ δ) : ‖D‖ ≤ 2*δ := by
  have nn := (norm_nonneg _).trans a
  apply D.opNorm_le_bound (by positivity)
  intro v
  have eq : D v = v.1 • D (1,0) + v.2 • D (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Prod.norm_def]
  have b := mul_le_mul (le_max_left ‖v.1‖ ‖v.2‖) a (norm_nonneg _) (by positivity)
  have c := mul_le_mul (le_max_right ‖v.1‖ ‖v.2‖) u (norm_nonneg _) (by positivity)
  linarith

namespace Setup
theorem Sequence.steps {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω}
    {G : ℕ → Lift} (h : u.Sequence w G) {t : ℂ} (ht : t ∈ ball (0:ℂ) q.ρ) :
    ComplexSteps (q.s/2) (fun n => (G n t).X) ∧ ComplexSteps (q.s/2) (fun n => (G n t).W) := by
  have good (i : ℕ) {z : Angles} (hz : z ∈ strip (q.s/2)) : GoodAt q i t z :=
    ⟨ht,smaller (q.run.floor i) hz⟩
  have sm (i : ℕ) := (h.st i).smooth.smooth t ht
  have bd (i : ℕ) {z : Angles} (hz : z ∈ strip (q.s/2)) : dist ((G i t).state z)
      ((G (i+1) t).state z) ≤ q.run.budget.cost i / 2 := by
    obtain ⟨d,eq⟩ := h.up i
    rw [eq,dist_comm]
    exact ((h.st i).step d (good (i+1) hz)).1
  simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at bd
  constructor
  · refine ⟨_,q.run.budget.summable,fun i z hz =>
      ((sm i).x z (good i hz).2).differentiableAt (by norm_num),?_,?_⟩
    · intro z hz
      refine ⟨1/2,fun i => ?_⟩
      rw [dist_eq_norm,one_div,inv_mul_eq_div]
      exact (bd i hz).1
    · intro i z hz
      rw [dist_eq_norm]
      refine (complex_axes_bound (δ := q.run.budget.cost i / 2) ?_ ?_).trans_eq (by ring)
      · exact (bd i hz).2.2.1
      · exact (bd i hz).2.1
  · refine ⟨_,q.run.budget.summable,fun i z hz =>
      ((sm i).w z (good i hz).2).differentiableAt (by norm_num),?_,?_⟩
    · intro z hz
      refine ⟨q.L^2 + 1 + ‖z.1‖ + (1+|ω|)*‖z.2‖,fun i => ?_⟩
      obtain ⟨d,eq⟩ := h.up i
      simp only [eq]
      exact d.potential_dist (good (i+1) hz)
    · intro i z hz
      rw [dist_eq_norm]
      refine (complex_axes_bound (δ := q.run.budget.cost i / 2) ?_ ?_).trans_eq (by ring)
      · exact (bd i hz).2.2.2.2
      · exact (bd i hz).2.2.2.1

end Setup

end PlasmaLean.Circular.CoilControl.Newton
